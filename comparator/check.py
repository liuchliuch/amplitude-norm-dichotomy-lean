#!/usr/bin/env python3
"""Build pinned upstream checking tools and compare the paper statements."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "comparator": ("leanprover/comparator", "d03acab154d269c06e60e4de7e4cc85deebff94b",
                   "9ccc1491fbf61fbbd45b40488a84e4700439c664de62b0e5a3cf146b28df458b"),
    "lean4export": ("leanprover/lean4export", "076e8e57707e813375e8f9da8bf989799ace9680",
                    "6841a09bbb920432388c6f260e3c43db3b9f73589b20658e0341c3b65104eb29"),
    "nanoda": ("ammkrn/nanoda_lib", "8de7e0c4ed3052745a7f8725164efd9e76d84c56",
               "3bb0cc0fb728e2c071d77abfa0cd6e3f36c9e4bfda51157af3724b262204dcfe"),
}


def run(command: list[str], cwd: Path, env: dict[str, str]) -> None:
    print("Running: " + " ".join(command), flush=True)
    subprocess.run(command, cwd=cwd, env=env, check=True)


def tool_paths(dest: Path) -> dict[str, Path]:
    sources = {name: dest / (repo.split("/")[1] + "-" + rev)
               for name, (repo, rev, _) in PINS.items()}
    return {
        "COMPARATOR_BIN": sources["comparator"] / ".lake/build/bin/comparator",
        "COMPARATOR_LEAN4EXPORT": sources["lean4export"] / ".lake/build/bin/lean4export",
        "COMPARATOR_NANODA": sources["nanoda"] / "target/release/nanoda_bin",
        "DEVELOPMENT_ADAPTER": sources["comparator"] / "scripts/fake-landrun.sh",
    }


def bootstrap(dest: Path, env: dict[str, str]) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    sources = {}
    for name, (repo, revision, digest) in PINS.items():
        archive = dest / (name + "-" + revision + ".tar.gz")
        if not archive.exists():
            print("Downloading pinned " + name, flush=True)
            urllib.request.urlretrieve(
                f"https://codeload.github.com/{repo}/tar.gz/{revision}", archive)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
            raise SystemExit("Archive checksum mismatch: " + str(archive))
        source = dest / (repo.split("/")[1] + "-" + revision)
        if not source.exists():
            with tarfile.open(archive) as bundle:
                # The hashes above identify upstream archives. Also reject paths
                # escaping the extraction directory before extracting them.
                for member in bundle.getmembers():
                    if not (dest / member.name).resolve().is_relative_to(dest):
                        raise SystemExit("Unsafe archive path: " + member.name)
                bundle.extractall(dest, filter="data")
        sources[name] = source
    # Both Lean tools target upstream 4.34.0; their unchanged Lean sources are
    # compiled with this project's patch release, 4.34.1.
    for name in ("comparator", "lean4export"):
        (sources[name] / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
    config = sources["comparator"] / "lakefile.toml"
    old = 'scope = "leanprover"\nname = "lean4export"\nrev = "master"'
    new = 'name = "lean4export"\npath = "../' + sources["lean4export"].name + '"'
    content = config.read_text()
    if old in content:
        config.write_text(content.replace(old, new))
        (sources["comparator"] / "lake-manifest.json").unlink(missing_ok=True)
    elif new not in content:
        raise SystemExit("Unexpected upstream Comparator dependency declaration")
    run(["lake", "build", "comparator", "lean4export"], sources["comparator"], env)
    run(["cargo", "build", "--release", "--locked"], sources["nanoda"], env)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bootstrap", action="store_true",
                        help="download, verify and build the three pinned tools")
    parser.add_argument("--tools-dir", type=Path,
                        default=ROOT / ".lake/comparator-tools")
    parser.add_argument("--development", action="store_true",
                        help="use upstream's UNSANDBOXED development adapter")
    args = parser.parse_args()
    dest = args.tools_dir.resolve()
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/git").is_file():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    # Verify Git before Lake inspects package remotes. In particular, an
    # unavailable macOS developer-tool license must not resemble a changed URL.
    run(["git", "--version"], ROOT, env)
    if args.bootstrap:
        bootstrap(dest, env)
    paths = tool_paths(dest)
    for key in ("COMPARATOR_BIN", "COMPARATOR_LEAN4EXPORT", "COMPARATOR_NANODA"):
        selected = env.get(key) or str(paths[key])
        if not Path(selected).is_file() and shutil.which(selected) is None:
            raise SystemExit(f"Missing {key}; run with --bootstrap or set {key}.")
        env[key] = selected
    if args.development:
        adapter = paths["DEVELOPMENT_ADAPTER"]
        if not adapter.is_file():
            raise SystemExit("Development adapter missing; supply --tools-dir or --bootstrap.")
        env["COMPARATOR_LANDRUN"] = str(adapter)
        print("UNSANDBOXED DEVELOPMENT RUN: using upstream fake-landrun.sh", flush=True)
    elif not env.get("COMPARATOR_LANDRUN") and shutil.which("landrun") is None:
        raise SystemExit("Landrun is required on Linux. On macOS, explicitly use --development.")
    run(["lake", "env", env["COMPARATOR_BIN"], "comparator/config.json"], ROOT, env)


if __name__ == "__main__":
    main()
