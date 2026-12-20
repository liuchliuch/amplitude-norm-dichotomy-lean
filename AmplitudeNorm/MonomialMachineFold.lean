import AmplitudeNorm.MonomialMachineBounds
import PlanarHom.ListFlattenMachines

noncomputable section
namespace AmplitudeNorm.MonomialMachineFold
open PlanarHom Complexity ListFlattenMachines MachineComposition

private theorem list_size_bound {α : Type} (e : BitEncoding α) (M : ℕ)
    (h : ∀ a, (e.encode a).length ≤ M) (xs : List α) :
    (e.list.encode xs).length ≤ 3 * (2*M+1) * xs.length + 1 := by
  apply (word_length_le_payload e xs).trans
  have hs : (xs.map (fun a => (e.encode a).length)).sum ≤ M * xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith [h a]
  rw [payloadSize_eq]
  nlinarith

def stateEncoding (G : Library) := BitEncoding.bool.list.prod G.entryEncoding.list

def entryCodeBound (G : Library) : ℕ :=
  Finset.univ.sup (fun a : G.EntryIndex => (G.entryEncoding.encode a).length)

private theorem state_size_bound (G : Library) (s : List Bool × List G.EntryIndex) :
    ((stateEncoding G).encode s).length ≤
      (6 * entryCodeBound G + 21) * (s.1.length + s.2.length) + 4 := by
  have hb := list_size_bound BitEncoding.bool 1 (fun a => by simp [BitEncoding.bool]) s.1
  have he := list_size_bound G.entryEncoding (entryCodeBound G)
    (fun a => Finset.le_sup (f := fun a => (G.entryEncoding.encode a).length) (Finset.mem_univ a)) s.2
  change ((BitEncoding.bool.list.prod G.entryEncoding.list).encode s).length ≤ _
  rw [BitEncoding.prod_length]
  nlinarith

private theorem fold_lengths {α : Type} (G : Library)
    (f : (List Bool × List G.EntryIndex) → α → (List Bool × List G.EntryIndex))
    (hb : ∀ s a, (f s a).1.length = s.1.length)
    (he : ∀ s a, (f s a).2.length ≤ s.2.length + 1)
    (s : List Bool × List G.EntryIndex) (xs : List α) :
    (xs.foldl f s).1.length = s.1.length ∧
      (xs.foldl f s).2.length ≤ s.2.length + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (f s a)
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨ht.1.trans (hb s a), by have := he s a; omega⟩

/-- The literal finite-alphabet state has a linear code bound along every prefix. -/
theorem prefix_size_bound {α : Type} (G : Library) (e : BitEncoding α)
    (f : (List Bool × List G.EntryIndex) → α → (List Bool × List G.EntryIndex))
    (hb : ∀ s a, (f s a).1.length = s.1.length)
    (he : ∀ s a, (f s a).2.length ≤ s.2.length + 1)
    (s : List Bool × List G.EntryIndex) (xs : List α) (i : ℕ) :
    ((stateEncoding G).encode ((xs.take i).foldl f s)).length ≤
      (Polynomial.C (6 * entryCodeBound G + 21) * Polynomial.X + Polynomial.C 4).eval
        (((stateEncoding G).prod e.list).encode (s, xs)).length := by
  have h := fold_lengths G f hb he s (xs.take i)
  apply (state_size_bound G ((xs.take i).foldl f s)).trans
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have htake : (xs.take i).length ≤ xs.length := by simp only [List.length_take]; exact Nat.min_le_right _ _
  have hx := BitEncoding.list_length_le e xs
  have hb' := BitEncoding.list_length_le BitEncoding.bool s.1
  have he' := BitEncoding.list_length_le G.entryEncoding s.2
  simp only [BitEncoding.prod_length, stateEncoding]
  omega

/-- A genuine supplied transition compiles to a variable-length circuit fold;
only elementary list-length invariants remain as semantic hypotheses. -/
theorem fp_fold {α : Type} (G : Library) (e : BitEncoding α)
    (f : (List Bool × List G.EntryIndex) → α → (List Bool × List G.EntryIndex))
    (hf : FP ((stateEncoding G).prod e) (stateEncoding G) (fun p => f p.1 p.2))
    (hb : ∀ s a, (f s a).1.length = s.1.length)
    (he : ∀ s a, (f s a).2.length ≤ s.2.length + 1) :
    FP ((stateEncoding G).prod e.list) (stateEncoding G) (fun p => p.2.foldl f p.1) :=
  ListFoldMachines.fp_foldl e (stateEncoding G) f hf
    (Polynomial.C (6 * entryCodeBound G + 21) * Polynomial.X + Polynomial.C 4)
    (fun s xs i _ => prefix_size_bound G e f hb he s xs i)

end AmplitudeNorm.MonomialMachineFold
