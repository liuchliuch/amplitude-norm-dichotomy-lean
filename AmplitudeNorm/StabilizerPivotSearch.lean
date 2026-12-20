import AmplitudeNorm.StabilizerRowOperations
import PlanarHom.ListReverseMachines

/-! An actual polynomial-time first-nonzero search for materialized binary rows. -/
namespace AmplitudeNorm.StabilizerPivotSearch
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives BinaryArithmetic

def step (k : ℕ) (b : Bool) : ℕ := if b then 0 else k + 1

theorem fp_step : FP (BitEncoding.nat.prod BitEncoding.bool) BitEncoding.nat (fun p => step p.1 p.2) := by
  have hb : FP (BitEncoding.nat.prod BitEncoding.bool) BitEncoding.bool (fun p => decide (p.2 = true)) :=
    (fp_snd BitEncoding.nat BitEncoding.bool).congr (fun _ => by simp)
  exact hb.ite (fp_const _ BitEncoding.nat 0)
    ((fp_fst BitEncoding.nat BitEncoding.bool).comp fp_successor)

theorem step_length (k : ℕ) (b : Bool) :
    (BitEncoding.nat.encode (step k b)).length ≤ (BitEncoding.nat.encode k).length + 2 := by
  cases b
  · have h := addBits_length_le false (Computability.encodeNat k) (Computability.encodeNat 1)
    simpa [step,addBits_encodeNat,BitEncoding.nat] using h
  · simp [step,BitEncoding.nat]

theorem fold_length (xs : List Bool) (k : ℕ) :
    (BitEncoding.nat.encode (xs.foldl step k)).length ≤
      (BitEncoding.nat.encode k).length + 2 * xs.length := by
  induction xs generalizing k with
  | nil => simp
  | cons b xs ih =>
    have h := ih (step k b)
    have hs := step_length k b
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem fp_fold : FP (BitEncoding.nat.prod BitEncoding.bool.list) BitEncoding.nat
    (fun p => p.2.foldl step p.1) := by
  apply ListFoldMachines.fp_foldl BitEncoding.bool BitEncoding.nat step fp_step
    (Polynomial.C 3 * Polynomial.X)
  intro k xs i hi
  have h := fold_length (xs.take i) k
  have hx := BitEncoding.list_length_le BitEncoding.bool xs
  have ht : (xs.take i).length ≤ xs.length := by simp only [List.length_take]; exact Nat.min_le_right _ _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,BitEncoding.prod_length]
  omega

theorem foldr_findIdx (xs : List Bool) :
    xs.foldr (fun b k => step k b) 0 = xs.findIdx id := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.foldr_cons,ih,List.findIdx_cons]; rfl

/-- The returned index equals the row length precisely for an all-zero row. -/
theorem fp_firstTrue : FP BitEncoding.bool.list BitEncoding.nat (List.findIdx id) := by
  have hr := ListReverseMachines.fp_reverse BitEncoding.bool
  have h := ((fp_const BitEncoding.bool.list BitEncoding.nat 0).pair hr).comp fp_fold
  exact h.congr (fun xs => by simp only [Function.comp_apply,List.foldl_reverse,foldr_findIdx])

end AmplitudeNorm.StabilizerPivotSearch
