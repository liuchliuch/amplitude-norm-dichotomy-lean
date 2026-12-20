#!/usr/bin/env python3
"""Rebuild the public entry, audit its source closure, and check theorem axioms.

This is a reproducible release check for this repository's ordinary Lean sources.
The lexical inventory is not Lean's parser or protection against malicious code.
Lean's successful build and transitive axiom reports provide the proof checks.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ENTRY = "AmplitudeNorm"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHALLENGE = Path("comparator/Challenge.lean")
SOLUTION = Path("comparator/Solution.lean")
SUMMARY = Path("verification/summary.json")
PAPER = Path("Paper/amplitude-norm-dichotomy.pdf")
VENDOR = Path("Vendor/CountingCore")
IGNORED_DIRS = {".lake", ".git", "__pycache__", ".pytest_cache"}
GENERATED_SUFFIXES = {
    ".aux", ".bbl", ".bcf", ".blg", ".fdb_latexmk", ".fls", ".log", ".out",
    ".pdf", ".pyc", ".run.xml", ".synctex.gz", ".toc", ".olean", ".ilean",
    ".o", ".a", ".so", ".dylib", ".zip",
}
IDENT = r"(?:[\w']+|«[^»\n]+»)(?:\.(?:[\w']+|«[^»\n]+»))*"
DECLARATION = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?P<modifiers>(?:(?:private|protected|noncomputable|public)\s+)*)"
    r"(?P<kind>theorem|lemma)\s+(?P<name>" + IDENT + r")"
)


def fail(message: str) -> None:
    raise RuntimeError(message)


def strip_comments_and_strings(source: str) -> str:
    """Blank nested comments and strings while preserving offsets and lines."""
    result = list(source)
    i, depth = 0, 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                result[i:i + 2] = "  "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                result[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif source.startswith("/-", i):
            result[i:i + 2] = "  "
            depth = 1
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                result[i] = " "
                i += 1
        elif source[i] == '\"':
            result[i] = " "
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    result[i] = " "
                    i += 1
                    if i < len(source):
                        if source[i] != "\n":
                            result[i] = " "
                        i += 1
                elif source[i] == '\"':
                    result[i] = " "
                    i += 1
                    break
                else:
                    if source[i] != "\n":
                        result[i] = " "
                    i += 1
            else:
                fail("Unterminated string literal")
        else:
            i += 1
    if depth:
        fail("Unterminated nested block comment")
    return "".join(result)


def release_paths() -> list[Path]:
    paths = []
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = [name for name in dirs if name not in IGNORED_DIRS]
        paths.extend(Path(folder) / name for name in files if name != ".DS_Store")
    return sorted(paths, key=lambda path: path.relative_to(ROOT).as_posix())


def verify_vendor() -> None:
    """Check both file membership and byte identity against the included record."""
    record = json.loads((ROOT / VENDOR / "PROVENANCE.json").read_text(encoding="utf-8"))
    expected = {entry["destination"]: entry["sha256"] for entry in record["files"]}
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in (ROOT / VENDOR).rglob("*.lean")}
    if not expected or len(expected) != len(record["files"]) or expected != actual:
        mismatch = sorted(k for k in expected.keys() | actual.keys()
                          if expected.get(k) != actual.get(k))
        fail(f"CountingCore provenance mismatch: {mismatch[:8]}")
    print(f"Vendor hashes passed for {len(actual)} source files.", flush=True)


def source_check(path: Path, code: str) -> None:
    prohibited = re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat)\b", code)
    bypass = re.search(r"\b(?:debug\.skipKernelTC|debug\.skipKernelTCOn|debug\.skipKernelChecking)\b", code)
    if prohibited or bypass:
        found = prohibited or bypass
        line = code.count("\n", 0, found.start()) + 1
        fail(f"Prohibited source token {found.group()!r}: {path.relative_to(ROOT)}:{line}")


def theorem_names(path: Path, code: str) -> list[str]:
    """Inventory this project's namespace/section and named theorem syntax."""
    declarations = {match.start("kind"): match for match in DECLARATION.finditer(code)}
    tokens = {match.start() for match in re.finditer(r"\b(?:theorem|lemma)\b", code)}
    if tokens != set(declarations):
        line = code.count("\n", 0, min(tokens ^ set(declarations))) + 1
        fail(f"Unsupported theorem declaration syntax: {path.relative_to(ROOT)}:{line}")
    events = []
    for match in re.finditer(
        r"(?m)^[ \t]*(?:(?P<namespace>namespace)\s+(?P<ns>" + IDENT + r")"
        r"|(?P<section>(?:noncomputable\s+)?section)(?:[ \t]+(?P<section_name>" + IDENT + r"))?"
        r"|(?P<end>end)(?:[ \t]+(?P<end_name>" + IDENT + r"))?)[ \t]*$", code
    ):
        events.append((match.start(), "scope", match))
    events.extend((match.start("kind"), "declaration", match) for match in declarations.values())
    scopes: list[tuple[str | None, bool]] = []
    names = []
    for _, kind, match in sorted(events):
        if kind == "declaration":
            if "private" in match.group("modifiers").split():
                continue
            name = match.group("name")
            if name.startswith("_root_."):
                name = name[len("_root_."):]
            else:
                prefixes = [name for name, is_namespace in scopes if is_namespace]
                name = ".".join(prefixes + [name])
            names.append(name)
        elif match.group("namespace"):
            name = match.group("ns")
            if name.startswith("_root_."):
                fail(f"Unsupported root namespace syntax: {path.relative_to(ROOT)}")
            scopes.append((name, True))
        elif match.group("section"):
            scopes.append((match.group("section_name"), False))
        else:
            if not scopes:
                fail(f"Unmatched end command: {path.relative_to(ROOT)}")
            expected_name, _ = scopes.pop()
            end_name = match.group("end_name")
            if end_name and end_name != expected_name:
                fail(f"Unrecognized scope nesting in {path.relative_to(ROOT)}: end {end_name}")
    return names


def comparison_targets(code: dict[Path, str]) -> list[str]:
    config = json.loads((ROOT / "comparator/config.json").read_text(encoding="utf-8"))
    names = config["theorem_names"]
    if set(config["permitted_axioms"]) != ALLOWED_AXIOMS or len(names) != len(set(names)):
        fail("Invalid comparison configuration")
    for relative in (CHALLENGE, SOLUTION):
        path = ROOT / relative
        if theorem_names(path, code[path]) != names:
            fail(f"Comparator targets disagree in {relative}")
    challenge = code[ROOT / CHALLENGE]
    cleaned, count = re.subn(r"(?m)^[ \t]+sorry[ \t]*$", "", challenge)
    if count != len(names):
        fail("Expected one challenge placeholder per comparison statement")
    source_check(ROOT / CHALLENGE, cleaned)
    imports = set(re.findall(r"(?m)^import\s+(\S+)", challenge))
    if imports != {"Counting.Complexity.SharpP", "AmplitudeNorm.EncodingCircuit",
                   "AmplitudeNorm.ZeroUnrestrictedOracle", "AmplitudeNorm.FixedFieldCoordinates",
                   "Mathlib.Analysis.SpecialFunctions.Pow.Real"}:
        fail("Unexpected challenge imports")
    return names


def inventory() -> tuple[dict[str, Path], dict[Path, str], set[str], list[str]]:
    paths = release_paths()
    lean_paths = [path for path in paths if path.suffix == ".lean"]
    code = {path: strip_comments_and_strings(path.read_text(encoding="utf-8")) for path in lean_paths}
    for path in lean_paths:
        if path.relative_to(ROOT) != CHALLENGE:
            source_check(path, code[path])
    # Comparator expects a statement-only challenge in a separate environment.
    # No admission is allowed in the library or in the proof bindings.
    targets = comparison_targets(code)
    if not targets:
        fail("No comparison targets")
    modules: dict[str, Path] = {}
    for path in lean_paths:
        relative = path.relative_to(ROOT)
        if relative.parts[0] == "comparator":
            continue
        if relative.name == "lakefile.lean":
            continue
        module_path = relative
        if relative.parts[:2] == ("Vendor", "CountingCore"):
            module_path = Path(*relative.parts[2:])
        module = ".".join(module_path.with_suffix("").parts)
        if module in modules:
            fail(f"Duplicate local module: {module}")
        modules[module] = path
    if ENTRY not in modules:
        fail(f"Missing public entry {ENTRY}.lean")
    active: set[str] = set()
    pending = [ENTRY]
    while pending:
        module = pending.pop()
        if module in active:
            continue
        active.add(module)
        for match in re.finditer(r"(?m)^\s*import\s+([^\n]+)", code[modules[module]]):
            for dependency in match.group(1).split():
                if dependency in modules:
                    pending.append(dependency)
                elif dependency.startswith(("AmplitudeNorm", "Counting.", "PlanarHom.", "Holant.")):
                    fail(f"Missing local dependency {dependency} imported by {module}")
                elif not dependency.startswith(("Mathlib.", "Lean.", "Std.", "Batteries.", "Init.")):
                    fail(f"Unexpected external dependency {dependency} imported by {module}")
    if active != set(modules):
        unused = sorted(str(modules[name].relative_to(ROOT)) for name in set(modules) - active)
        fail("Unreachable production Lean sources: " + ", ".join(unused))
    names = []
    for module in sorted(active):
        names.extend(theorem_names(modules[module], code[modules[module]]))
    duplicates = [name for name, count in Counter(names).items() if count != 1]
    if duplicates:
        fail("Duplicate theorem inventory names: " + ", ".join(sorted(duplicates)))
    if not names:
        fail("Empty theorem inventory")
    return modules, code, active, sorted(names)


def run(command: list[str], log: Path) -> None:
    print("Running: " + " ".join(command), flush=True)
    with log.open("w", encoding="utf-8") as handle:
        process = subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   text=True, encoding="utf-8", errors="replace")
        assert process.stdout is not None
        for line in process.stdout:
            handle.write(line)
            # Axiom reports are deliberately kept out of ordinary terminal output.
            if not log.name.endswith("axioms.log"):
                print(line, end="", flush=True)
        status = process.wait()
    if status:
        fail(f"Command exited {status}; details: {log.relative_to(ROOT)}")


def check_axiom_reports(log: Path, expected: list[str]) -> list[str]:
    text = log.read_text(encoding="utf-8")
    pattern = re.compile(
        r"'(?P<name>[^'\n]+(?:'[^'\n]*)?)' "
        r"(?:depends on axioms:\s*\[(?P<axioms>[^]]*)\]|(?P<none>does not depend on any axioms))"
    )
    reports: list[str] = []
    used: set[str] = set()
    position = 0
    for match in pattern.finditer(text):
        if text[position:match.start()].strip():
            fail("Unparsed axiom-audit output: " + text[position:match.start()].strip()[:240])
        reports.append(match.group("name"))
        axioms = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", match.group("axioms") or ""))
        if axioms - ALLOWED_AXIOMS:
            fail(f"Unexpected axioms for {match.group('name')}: {sorted(axioms - ALLOWED_AXIOMS)}")
        used.update(axioms)
        position = match.end()
    if text[position:].strip():
        fail("Unparsed axiom-audit output: " + text[position:].strip()[:240])
    if Counter(reports) != Counter(expected):
        missing = list((Counter(expected) - Counter(reports)).elements())
        extra = list((Counter(reports) - Counter(expected)).elements())
        fail(f"Axiom report inventory mismatch; missing={missing[:8]}, extra={extra[:8]}")
    return sorted(used)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="Write a compact JSON result and release source hashes")
    parser.add_argument("--skip-build", action="store_true", help="Audit existing build outputs; record that no build was run")
    args = parser.parse_args()
    temporary = ROOT / ".lake" / "release-audit"
    temporary.mkdir(parents=True, exist_ok=True)
    # Fail before Lake inspects package remotes if the system Git is unavailable.
    run(["git", "--version"], temporary / "git.log")
    verify_vendor()
    if not args.skip_build:
        run(["lake", "build", ENTRY, "Challenge", "Solution"], temporary / "build.log")
    modules, code, active, names = inventory()
    print(f"Source scan passed: {len(active)} reachable production modules, {len(names)} public theorems/lemmas.", flush=True)
    targets = comparison_targets(code)
    audit_file = temporary / "Axioms.lean"
    audit_file.write_text("import " + ENTRY + "\n\n" + "\n".join("#print axioms " + name for name in names) + "\n", encoding="utf-8")
    axiom_log = temporary / "axioms.log"
    run(["lake", "env", "lean", str(audit_file.relative_to(ROOT))], axiom_log)
    used_axioms = check_axiom_reports(axiom_log, names)
    solution_file = temporary / "SolutionAxioms.lean"
    solution_file.write_text("import Solution\n\n" + "\n".join("#print axioms " + name for name in targets) + "\n", encoding="utf-8")
    solution_log = temporary / "solution-axioms.log"
    run(["lake", "env", "lean", str(solution_file.relative_to(ROOT))], solution_log)
    solution_axioms = check_axiom_reports(solution_log, targets)
    report_path = args.report.resolve() if args.report else None
    hashes = {}
    for path in release_paths():
        relative = path.relative_to(ROOT)
        if relative == SUMMARY or path.resolve() == report_path or any(path.name.endswith(suffix) for suffix in GENERATED_SUFFIXES):
            continue
        hashes[relative.as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    inventory_sha256 = hashlib.sha256("".join(f"{path}\t{digest}\n" for path, digest in hashes.items()).encode()).hexdigest()
    report = {
        "status": "passed", "entry": ENTRY, "build_ran": not args.skip_build,
        "production_modules": len(active),
        "project_modules": sum(name == ENTRY or name.startswith("AmplitudeNorm.") for name in active),
        "vendor_modules": sum(str(modules[name].relative_to(ROOT)).startswith("Vendor/CountingCore/") for name in active),
        "public_theorems_and_lemmas": len(names), "axiom_reports": len(names),
        "allowed_axioms": sorted(ALLOWED_AXIOMS), "used_axioms": used_axioms,
        "comparison_theorems": targets, "comparison_axioms": solution_axioms,
        "challenge_only_placeholders": len(targets), "challenge": CHALLENGE.as_posix(),
        "vendor_hashes_checked": True,
        "source_inventory_sha256": inventory_sha256, "release_source_sha256": hashes,
        "scope": "Public entry and every retained production Lean source. Public theorem and lemma checks include CountingCore. The comparison proof bindings are audited separately. External packages are outside the source inventory.",
    }
    if (ROOT / PAPER).exists():
        report["paper_pdf_sha256"] = hashlib.sha256((ROOT / PAPER).read_bytes()).hexdigest()
    if report_path:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Saved report: {report_path}", flush=True)
    print(f"Proof bindings passed: {len(targets)} transitive axiom reports.", flush=True)
    print(f"Axiom audit passed: {len(names)} exact reports; only {', '.join(used_axioms) or 'no axioms'}.", flush=True)
    print(f"Release source inventory: {len(hashes)} files; SHA256 {inventory_sha256}.", flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, ValueError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        raise SystemExit(1)
