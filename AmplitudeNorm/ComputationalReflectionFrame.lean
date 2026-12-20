import AmplitudeNorm.ComputationalReflectionTranslation
import AmplitudeNorm.CliffordStabilizers
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The final algebraic common-frame calculation for weighted reflections.
All frame changes are coordinate transformations, never additional gates. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflectionFrame
open ComputationalReflection PauliCentralizer PauliAlgebra CliffordStabilizers
open scoped BigOperators

def commonFrame (η : ℂ) (hη : Complex.normSq η=1) : DiagonalUnaryFrame where
  entry b := if b then η else 1
  unit_modulus b := by
    cases b
    · simp
    · simp only [ite_true]
      have hn : ‖η‖^2=1 := by rw [←Complex.normSq_eq_norm_sq,hη]
      nlinarith [norm_nonneg η]

theorem local_frame_weight (η : ℂ) (hη : Complex.normSq η=1)
    (r : ℂ) (v b x : Bool)
    (hr : r * (if v then η^2 else 1)=(if b then (-1:ℂ) else 1)) :
    star ((commonFrame η hη).entry (Bool.xor v x)) *
      (if x then r else 1) * (commonFrame η hη).entry x =
      (if v then star η else 1) * (if b && x then (-1:ℂ) else 1) := by
  have hs : star η*η=1 := by
    change (starRingEnd ℂ) η*η=1
    rw [←Complex.normSq_eq_conj_mul_self,hη]
    rfl
  have he : star η=η⁻¹ := eq_inv_of_mul_eq_one_left hs
  have hn : η ≠ 0 := by intro hz; simp [hz] at hη
  cases v <;> cases b <;> cases x <;> simp_all [commonFrame]
  all_goals field_simp at *
  all_goals linear_combination hr

def normalization {n : ℕ} (η c : ℂ) (v : Bits n) : ℂ :=
  c * ∏ i, if v i then star η else 1

theorem framed_weight {n : ℕ} (η : ℂ) (hη : Complex.normSq η=1)
    (c : ℂ) (r : Fin n → ℂ) (v b x : Bits n)
    (hr : ∀i, r i * (if v i then η^2 else 1)=(if b i then (-1:ℂ) else 1)) :
    star ((commonFrame η hη).tensorEntry (ComputationalReflection.translate v x)) *
      (c * ∏i, if x i then r i else 1) * (commonFrame η hη).tensorEntry x =
      normalization η c v * sign b x := by
  calc
    _ = c * ∏i, (star ((commonFrame η hη).entry (Bool.xor (v i) (x i))) *
        (if x i then r i else 1) * (commonFrame η hη).entry (x i)) := by
      simp only [DiagonalUnaryFrame.tensorEntry,ComputationalReflection.translate,star_prod,Finset.prod_mul_distrib]
      ring
    _ = c * ∏i, ((if v i then star η else 1) * (if b i && x i then (-1:ℂ) else 1)) := by
      congr 1
      exact Finset.prod_congr rfl (fun i hi => local_frame_weight η hη (r i) (v i) (b i) (x i) (hr i))
    _ = normalization η c v * sign b x := by
      rw [Finset.prod_mul_distrib]
      simp only [normalization,sign]
      ring

theorem framed_matrix_eq {n : ℕ} (R : QMatrix n)
    (η : ℂ) (hη : Complex.normSq η=1) (c : ℂ) (r : Fin n → ℂ) (v b : Bits n)
    (hr : ∀i, r i * (if v i then η^2 else 1)=(if b i then (-1:ℂ) else 1))
    (hR : ∀y x, R y x=if y=ComputationalReflection.translate v x then c*∏i,if x i then r i else 1 else 0) :
    (commonFrame η hη).conjugate R = normalization η c v • pauliMatrix v b 0 := by
  ext y x
  rw [DiagonalUnaryFrame.conjugate,hR]
  by_cases hyx : y=ComputationalReflection.translate v x
  · subst y
    simp only [ite_true]
    rw [framed_weight η hη c r v b x hr]
    change normalization η c v * sign b x = normalization η c v *
      (Complex.I^0 * sign b x * (if ComputationalReflection.translate v x=ComputationalReflection.translate v x then 1 else 0))
    simp only [pow_zero,one_mul,ite_true,mul_one]
  · rw [if_neg hyx]
    change _ = normalization η c v *
      (Complex.I^0 * sign b x * (if y=ComputationalReflection.translate v x then 1 else 0))
    rw [if_neg hyx]
    simp

theorem sign_square_phase (z ε : ℂ) (hε : ε=1 ∨ ε=-1) (h : z*z*ε=1) :
    ∃k : Fin 4, z=Complex.I^k.val := by
  rcases hε with rfl | rfl
  · have hf : (z-1)*(z+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp hf with hz | hz
    · exact ⟨0,by simpa using sub_eq_zero.mp hz⟩
    · refine ⟨2,?_⟩
      have he := eq_neg_of_add_eq_zero_left hz
      simpa using he
  · have hf : (z-Complex.I)*(z+Complex.I)=0 := by
      have hi := Complex.I_sq
      linear_combination -h-hi
    rcases mul_eq_zero.mp hf with hz | hz
    · exact ⟨1,by simpa using sub_eq_zero.mp hz⟩
    · refine ⟨3,?_⟩
      have he := eq_neg_of_add_eq_zero_left hz
      simpa [pow_succ,Complex.I_mul_I] using he

theorem scalar_pauli_of_involution {n : ℕ} (c : ℂ) (v b : Bits n)
    (h : (c • pauliMatrix v b 0)*(c • pauliMatrix v b 0)=(1 : QMatrix n)) :
    IsPauli (c • pauliMatrix v b 0) := by
  have hself (a : Bits n) : xorBits a a=fun _=>false := by
    funext i
    cases ha : a i <;> simp [xorBits,ha]
  have hp : pauliMatrix v b 0 * pauliMatrix v b 0 = sign b v • (1 : QMatrix n) := by
    simp only [pauli_eq_XZ,Fin.val_zero,pow_zero,one_smul]
    rw [XZ_mul,hself,hself,X_zero,Z_zero,Matrix.mul_one]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hp,smul_smul] at h
  have he : c*c*sign b v=1 := by
    simpa using congrArg (fun M : QMatrix n => M (fun _=>false) (fun _=>false)) h
  obtain ⟨k,hk⟩ := sign_square_phase c (sign b v) (sign_eq_one_or_neg_one b v) he
  rw [hk]
  exact phase_isPauli _ ⟨v,b,0,rfl⟩

/-- Tensor-weight ratios in one common equatorial frame force a literal Pauli,
including the correct discrete global phase. Involution suffices here; no
Hermitian-basis expansion or physical frame operation is assumed. -/
theorem framed_reflection_isPauli {n : ℕ} (R : QMatrix n) (hRR : R*R=1)
    (η : ℂ) (hη : Complex.normSq η=1) (c : ℂ) (r : Fin n → ℂ) (v b : Bits n)
    (hr : ∀i, r i * (if v i then η^2 else 1)=(if b i then (-1:ℂ) else 1))
    (hR : ∀y x, R y x=if y=ComputationalReflection.translate v x then c*∏i,if x i then r i else 1 else 0) :
    IsPauli ((commonFrame η hη).conjugate R) := by
  have he := framed_matrix_eq R η hη c r v b hr hR
  rw [he]
  apply scalar_pauli_of_involution
  rw [←he,←DiagonalUnaryFrame.conjugate_mul,hRR,DiagonalUnaryFrame.conjugate_one]

/-- A unit-modulus algebraic ratio admits an algebraic unit-modulus square-root
frame. This fixed coordinate choice is not an efficient input-dependent task. -/
theorem exists_algebraic_frame_phase (q : ℂ) (hq : Complex.normSq q=1)
    (hqa : IsAlgebraic ℚ q) :
    ∃η : ℂ, Complex.normSq η=1 ∧ IsAlgebraic ℚ η ∧ η^2=q⁻¹ := by
  obtain ⟨η,he⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (by decide : 0<2)
  have ha : IsAlgebraic ℚ η := IsAlgebraic.of_pow (by decide : 0<2) (by rw [he]; exact hqa.inv)
  have hn := congrArg Complex.normSq he
  simp only [map_pow,map_inv₀,hq,inv_one] at hn
  exact ⟨η,by nlinarith [Complex.normSq_nonneg η],ha,he⟩

theorem commonFrame_algebraic (η : ℂ) (hη : Complex.normSq η=1)
    (ha : IsAlgebraic ℚ η) : ∀b, IsAlgebraic ℚ ((commonFrame η hη).entry b) := by
  intro b
  cases b
  · exact isAlgebraic_one
  · exact ha

end AmplitudeNorm.ComputationalReflectionFrame
