import AmplitudeNorm.PhysicalModel
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Computational-basis boundary contraction

Ancilla preparation is zero extension along the literal port encoding; final
postselection is coordinate restriction. Their norm bounds are proved here.
The final gadget theorem explicitly assumes unitarity of the full circuit
matrix: deriving that premise from placed library gates is a separate obligation.
-/
namespace AmplitudeNorm

open scoped BigOperators
open WithLp

theorem fillPorts_injective {m n : ℕ} (ports : Fin m ↪ Fin n)
    (fixedBits : Bits n) : Function.Injective (fillPorts ports fixedBits) := by
  intro x y h
  funext j
  have h' := congrFun h (ports j)
  simpa only [fillPorts_on_port] using h'

noncomputable def boundaryEncoding {m n : ℕ} (ports : Fin m ↪ Fin n)
    (fixedBits : Bits n) : Bits m ↪ Bits n :=
  ⟨fillPorts ports fixedBits, fillPorts_injective ports fixedBits⟩

section Coordinates
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Computational-basis preparation, with zero amplitude outside the encoded subspace. -/
noncomputable def basisEmbed (e : α ↪ β) (v : EuclideanSpace ℂ α) : EuclideanSpace ℂ β :=
  toLp 2 (Function.extend e (ofLp v) (fun _ => 0))

/-- Computational-basis postselection: retain just the selected coordinates. -/
noncomputable def basisProject (e : α ↪ β) (v : EuclideanSpace ℂ β) : EuclideanSpace ℂ α :=
  toLp 2 (fun a => v (e a))

omit [Fintype α] [Fintype β] in
@[simp] theorem basisEmbed_on (e : α ↪ β) (v : EuclideanSpace ℂ α) (a : α) :
    basisEmbed e v (e a) = v a := by
  simpa only [basisEmbed, PiLp.toLp_apply] using e.injective.extend_apply (ofLp v) (fun _ => (0 : ℂ)) a

omit [Fintype α] [Fintype β] in
theorem basisEmbed_off (e : α ↪ β) (v : EuclideanSpace ℂ α) (b : β)
    (hb : b ∉ Set.range e) : basisEmbed e v b = 0 := by
  simpa only [basisEmbed, PiLp.toLp_apply] using Function.extend_apply' (ofLp v) (fun _ => (0 : ℂ)) b hb

theorem basisEmbed_norm (e : α ↪ β) (v : EuclideanSpace ℂ α) :
    ‖basisEmbed e v‖ = ‖v‖ := by
  classical
  have hs : ∑ b, ‖basisEmbed e v b‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
    calc
      _ = ∑ b ∈ Finset.univ.image e, ‖basisEmbed e v b‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        have hbr : b ∉ Set.range e := by simpa using hb
        simp [basisEmbed_off e v b hbr]
      _ = _ := by rw [Finset.sum_image]; simp; exact fun _ _ _ _ h => e.injective h
  have hsq : ‖basisEmbed e v‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [PiLp.norm_sq_eq_of_L2] using hs
  nlinarith [norm_nonneg (basisEmbed e v), norm_nonneg v]

theorem basisProject_norm_le (e : α ↪ β) (v : EuclideanSpace ℂ β) :
    ‖basisProject e v‖ ≤ ‖v‖ := by
  classical
  have hs : ∑ a, ‖v (e a)‖ ^ 2 ≤ ∑ b, ‖v b‖ ^ 2 := by
    calc
      _ = ∑ b ∈ Finset.univ.image e, ‖v b‖ ^ 2 := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h => e.injective h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hsq : ‖basisProject e v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [PiLp.norm_sq_eq_of_L2, basisProject, PiLp.toLp_apply] using hs
  nlinarith [norm_nonneg (basisProject e v), norm_nonneg v]

variable [DecidableEq α] [DecidableEq β]

/-- Rectangular matrix obtained by fixing input ancillas and postselecting output bits. -/
noncomputable def boundaryMatrix {γ : Type*} (ei : α ↪ β) (eo : γ ↪ β)
    (U : Matrix β β ℂ) : Matrix γ α ℂ := fun y x => U (eo y) (ei x)

theorem boundaryMatrix_apply {γ : Type*} [Fintype γ]
    (ei : α ↪ β) (eo : γ ↪ β) (U : Matrix β β ℂ) (v : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (boundaryMatrix ei eo U) v =
      basisProject eo (Matrix.toEuclideanLin U (basisEmbed ei v)) := by
  classical
  apply PiLp.ext
  intro y
  change (∑ x, U (eo y) (ei x) * v x) =
    ∑ b, U (eo y) b * basisEmbed ei v b
  calc
    _ = ∑ b ∈ Finset.univ.image ei, U (eo y) b * basisEmbed ei v b := by
      rw [Finset.sum_image]
      simp
      exact fun _ _ _ _ h => ei.injective h
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have hbr : b ∉ Set.range ei := by simpa using hb
      simp [basisEmbed_off ei v b hbr]

/-- A genuine unitary full-width matrix has a contractive computational-basis boundary map. -/
theorem boundaryMatrix_norm_le {γ : Type*} [Fintype γ]
    (ei : α ↪ β) (eo : γ ↪ β) (U : Matrix β β ℂ)
    (hU : U.conjTranspose * U = 1) (hU' : U * U.conjTranspose = 1)
    (v : EuclideanSpace ℂ α) : ‖Matrix.toEuclideanLin (boundaryMatrix ei eo U) v‖ ≤ ‖v‖ := by
  classical
  have hu : Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) U ∈ unitary (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β) := by
    apply Unitary.mem_iff.mpr
    constructor
    · simpa only [← Matrix.star_eq_conjTranspose, map_mul, map_star, map_one] using
        congrArg (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)) hU
    · simpa only [← Matrix.star_eq_conjTranspose, map_mul, map_star, map_one] using
        congrArg (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ)) hU'
  rw [boundaryMatrix_apply]
  calc
    _ ≤ ‖Matrix.toEuclideanLin U (basisEmbed ei v)‖ := basisProject_norm_le _ _
    _ = ‖basisEmbed ei v‖ := ContinuousLinearMap.norm_map_of_mem_unitary hu _
    _ = ‖v‖ := basisEmbed_norm _ _
end Coordinates

/-- Conditional only on full-circuit unitarity, not on an abstract extraction bound. -/
theorem Gadget.norm_le_of_circuit_unitary {G : Library} {m n : ℕ} (T : Gadget G m n)
    (hU : T.circuit.eval.conjTranspose * T.circuit.eval = 1)
    (hU' : T.circuit.eval * T.circuit.eval.conjTranspose = 1)
    (v : EuclideanSpace ℂ (Bits m)) : ‖Matrix.toEuclideanLin T.matrix v‖ ≤ ‖v‖ := by
  exact boundaryMatrix_norm_le (boundaryEncoding T.inputPorts T.initialBits)
    (boundaryEncoding T.outputPorts T.finalBits) T.circuit.eval hU hU' v

end AmplitudeNorm
