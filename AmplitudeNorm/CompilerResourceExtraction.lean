import AmplitudeNorm.CompilerTargetChart
import AmplitudeNorm.PhysicalExtraction
import AmplitudeNorm.GadgetTensor
import AmplitudeNorm.GadgetBoundaries

/-! The physical composition that consumes a compiled resource. The preparation,
identity data wires, and extractor are actual forward gadgets. -/
noncomputable section
namespace AmplitudeNorm.CompilerResourceExtraction
open PhysicalExtraction PhysicalCompilerWord CircuitTensor

 def attachExtract {G : Library} {k n p : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+n) p) : Gadget G (0+n) p :=
  GadgetComposition.compose (GadgetTensor.tensor P (identity G n)) D

 theorem attachExtract_length {G : Library} {k n p : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+n) p) :
    (attachExtract P D).circuit.length = P.circuit.length + D.circuit.length := by
  rw [attachExtract, GadgetComposition.compose_length, GadgetTensor.tensor_length]
  rfl

 theorem attachExtract_matrix {G : Library} {k n p : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+n) p)
    (y : Bits p) (x : Bits n) (e : Bits 0) :
    (attachExtract P D).matrix y (join e x) =
      gadgetExtracted D (WithLp.toLp 2 (fun a => P.matrix a e)) y x := by
  rw [attachExtract, GadgetComposition.compose_matrix, Matrix.mul_apply]
  rw [← (bitsEquiv k n).sum_comp (fun z => D.matrix y z *
    (GadgetTensor.tensor P (identity G n)).matrix z (join e x))]
  rw [Fintype.sum_prod_type]
  change (∑ a : Bits k, ∑ b : Bits n, D.matrix y (join a b) *
    (GadgetTensor.tensor P (identity G n)).matrix (join a b) (join e x)) = _
  simp only [GadgetTensor.tensor_matrix_join, identity_matrix, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl


theorem gadgetExtracted_smul {G : Library} {k n p : ℕ}
    (D : Gadget G (k+n) p) (s : ℂ) (r : EuclideanSpace ℂ (Bits k)) :
    gadgetExtracted D (s • r) = s • gadgetExtracted D r := by
  ext y x
  simp only [gadgetExtracted, extracted, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

 theorem gadgetOperator_smul {G : Library} {k n p : ℕ}
    (D : Gadget G (k+n) p) (s : ℂ) (r : EuclideanSpace ℂ (Bits k)) :
    gadgetOperator D (s • r) = s • gadgetOperator D r := by
  ext v y
  simp only [gadgetOperator, gadgetExtracted_smul]
  change ((s • gadgetExtracted D r).mulVec v.ofLp) y = s * ((gadgetExtracted D r).mulVec v.ofLp) y
  rw [Matrix.smul_mulVec]
  rfl

/-- An actual rectangular extractor supplies the unrestricted-input operator
error bound. Its exact resource identity is explicit; contractivity is proved
from the physical gadget and is not an extra assumption. -/
theorem normalized_extraction_error {G : Library} {k n p : ℕ}
    (D : Gadget G (k+n) p) (actual target : EuclideanSpace ℂ (Bits k))
    (s κ : ℂ) (hs : s ≠ 0) (hκ : κ ≠ 0)
    (M : EuclideanSpace ℂ (Bits n) →L[ℂ] EuclideanSpace ℂ (Bits p))
    (hcertificate : gadgetOperator D target = κ • M) :
    ‖(s * κ)⁻¹ • gadgetOperator D (s • actual) - M‖ ≤
      ‖κ‖⁻¹ * ‖actual - target‖ := by
  rw [gadgetOperator_smul, smul_smul]
  have hmul : (s * κ)⁻¹ * s = κ⁻¹ := by field_simp
  rw [hmul]
  have hc : κ⁻¹ • gadgetOperator D target = M := by
    rw [hcertificate, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [← hc]
  rw [← smul_sub κ⁻¹ (gadgetOperator D actual) (gadgetOperator D target), norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_left (gadget_operator_error D actual target)
    (inv_nonneg.mpr (norm_nonneg κ))

def attachedOperator {G : Library} {k n p : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+n) p) :
    EuclideanSpace ℂ (Bits n) →L[ℂ] EuclideanSpace ℂ (Bits p) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (fun y x => (attachExtract P D).matrix y (join Fin.elim0 x)))

 theorem attachedOperator_eq {G : Library} {k n p : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+n) p) :
    attachedOperator P D =
      gadgetOperator D (WithLp.toLp 2 (fun a => P.matrix a Fin.elim0)) := by
  unfold attachedOperator gadgetOperator
  congr 2
  ext y x
  exact attachExtract_matrix P D y x Fin.elim0

/-- The normalized error is for the matrix of the actual concatenated circuit,
with its empty preparation input canonically removed. -/
theorem attached_normalized_error {G : Library} {k n p : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+n) p)
    (actual target : EuclideanSpace ℂ (Bits k))
    (s κ : ℂ) (hs : s ≠ 0) (hκ : κ ≠ 0)
    (hprepare : WithLp.toLp 2 (fun a => P.matrix a Fin.elim0) = s • actual)
    (M : EuclideanSpace ℂ (Bits n) →L[ℂ] EuclideanSpace ℂ (Bits p))
    (hcertificate : gadgetOperator D target = κ • M) :
    ‖(s * κ)⁻¹ • attachedOperator P D - M‖ ≤ ‖κ‖⁻¹ * ‖actual - target‖ := by
  rw [attachedOperator_eq, hprepare]
  exact normalized_extraction_error D actual target s κ hs hκ M hcertificate

/-- Initializing the selected computational basis vector absorbs its known
frame phase into the preparation scalar; no frame-change gate is introduced. -/
theorem pinInput_of_sector_output {G : Library} {k n : ℕ}
    (T : Gadget G k k) (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (x : Bits k) (phase s : ℂ) (hphase : phase ≠ 0)
    (v : Option (Fin n) → ℂ)
    (hinit : embed.mulVec (Pi.single none 1) = phase • Pi.single x 1)
    (houtput : T.matrix.mulVec (embed.mulVec (Pi.single none 1)) = s • embed.mulVec v) :
    WithLp.toLp 2 (fun a => (T.pinInput x).matrix a Fin.elim0) =
      (s / phase) • (WithLp.toLp 2 (embed.mulVec v) : EuclideanSpace ℂ (Bits k)) := by
  rw [hinit, Matrix.mulVec_smul, Matrix.mulVec_single_one] at houtput
  apply PiLp.ext
  intro y
  change (T.pinInput x).matrix y Fin.elim0 = (s / phase) * (embed.mulVec v) y
  rw [Gadget.pinInput_matrix]
  have he := congrFun houtput y
  simp only [Pi.smul_apply, smul_eq_mul] at he
  change phase * T.matrix y x = s * (embed.mulVec v) y at he
  apply mul_left_cancel₀ hphase
  rw [he]
  field_simp

end AmplitudeNorm.CompilerResourceExtraction
