import AmplitudeNorm.CompactStabilizerGroup

/-! Exact signed-group overlap counting. Nonzero state overlap excludes
opposite signed Paulis; the projector trace then counts the literal intersection. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}

def overlap (v w : Bits n → ℂ) : ℂ := star v ⬝ᵥ w

theorem overlap_adjoint (P : QMatrix n) (v w : Bits n → ℂ) :
    overlap (P.mulVec v) w = overlap v (P.conjTranspose.mulVec w) := by
  unfold overlap
  rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]

theorem overlap_star (v w : Bits n → ℂ) : star (overlap v w)=overlap w v := by
  unfold overlap dotProduct
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [star_mul,Pi.star_apply,star_star]

theorem trace_density_product (v w : Bits n → ℂ) :
    (density v*density w).trace = (Complex.normSq (overlap v w) : ℂ) := by
  rw [density,density,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec]
  rw [dotProduct_smul,smul_eq_mul]
  change overlap v w * (v ⬝ᵥ star w) = _
  have he : v ⬝ᵥ star w=star (overlap v w) := by
    rw [overlap_star]
    exact dotProduct_comm _ _
  rw [he,Complex.normSq_eq_conj_mul_self]
  exact mul_comm _ _

theorem no_opposite_of_overlap {v w : Bits n → ℂ} (hvw : overlap v w ≠ 0)
    {P Q : QMatrix n} (hP : P.conjTranspose=P)
    (hv : P.mulVec v=v) (hw : Q.mulVec w=w) : P ≠ -Q := by
  intro he
  have h := overlap_adjoint P v w
  rw [hv,hP,he,Matrix.neg_mulVec,hw] at h
  have hz : overlap v w=0 := by
    simp only [overlap,dotProduct_neg] at h
    unfold overlap
    linear_combination h/2
  exact hvw hz

theorem trace_hermitian_product {P Q : QMatrix n} (hp : IsPauli P) (hq : IsPauli Q)
    (hhp : P.conjTranspose=P) (hhq : Q.conjTranspose=Q) :
    (P*Q).trace=if P=Q then (2 : ℂ)^n else if P= -Q then -(2 : ℂ)^n else 0 := by
  classical
  have hp2 := hermitian_square hp hhp
  have hq2 := hermitian_square hq hhq
  by_cases he : P=Q
  · subst Q
    rw [hp2,if_pos rfl]
    simp [Matrix.trace_one]
  rw [if_neg he]
  by_cases hn : P= -Q
  · rw [if_pos hn,hn,Matrix.neg_mul,hq2,Matrix.trace_neg]
    simp [Matrix.trace_one]
  rw [if_neg hn]
  rcases commute_or_anticommute hp hq with h | h
  · apply trace_hermitian_pauli (mul_isPauli hp hq)
    · simpa only [Matrix.conjTranspose_mul,hhp,hhq] using h.symm
    · intro heq
      apply he
      have h := congrArg (· * Q) heq
      simpa only [Matrix.mul_assoc,hq2,Matrix.mul_one,Matrix.one_mul] using h
    · intro heq
      apply hn
      have h := congrArg (· * Q) heq
      simpa only [Matrix.mul_assoc,hq2,Matrix.mul_one,Matrix.neg_mul,Matrix.one_mul] using h
  · have ht := congrArg Matrix.trace h
    rw [Matrix.trace_neg,Matrix.trace_mul_comm Q P] at ht
    linear_combination ht/2

namespace SignedGroup

def inter (S T : SignedGroup n) : SignedGroup n where
  carrier := S.carrier ∩ T.carrier
  one_mem := Finset.mem_inter.mpr ⟨S.one_mem,T.one_mem⟩
  mul_mem P hP Q hQ := Finset.mem_inter.mpr
    ⟨S.mul_mem P (Finset.mem_inter.mp hP).1 Q (Finset.mem_inter.mp hQ).1,
      T.mul_mem P (Finset.mem_inter.mp hP).2 Q (Finset.mem_inter.mp hQ).2⟩
  pauli P hP := S.pauli P (Finset.mem_inter.mp hP).1
  hermitian P hP := S.hermitian P (Finset.mem_inter.mp hP).1
  minus_one_not_mem h := S.minus_one_not_mem (Finset.mem_inter.mp h).1

theorem trace_sum_product (S T : SignedGroup n)
    (hopp : ∀P∈S.carrier, ∀Q∈T.carrier, P ≠ -Q) :
    ((∑P∈S.carrier,P)*(∑Q∈T.carrier,Q)).trace =
      ((S.carrier ∩ T.carrier).card : ℂ)*(2 : ℂ)^n := by
  classical
  rw [Matrix.sum_mul,Matrix.trace_sum]
  have he (P : QMatrix n) (hP : P ∈ S.carrier) :
      (P*(∑Q∈T.carrier,Q)).trace=if P∈T.carrier then (2 : ℂ)^n else 0 := by
    rw [Matrix.mul_sum,Matrix.trace_sum]
    have hh : (∑Q∈T.carrier,(P*Q).trace)=∑Q∈T.carrier,if P=Q then (2 : ℂ)^n else 0 := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [trace_hermitian_product (S.pauli P hP) (T.pauli Q hQ)
        (S.hermitian P hP) (T.hermitian Q hQ),if_neg (hopp P hP Q hQ)]
    rw [hh,Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl he]
  rw [← Finset.sum_filter]
  have hf : S.carrier.filter (fun P => P∈T.carrier)=S.carrier∩T.carrier := by
    ext P; simp
  rw [hf,Finset.sum_const,nsmul_eq_mul]

theorem average_overlap (S T : SignedGroup n)
    (hopp : ∀P∈S.carrier, ∀Q∈T.carrier, P ≠ -Q) :
    (S.average*T.average).trace =
      (S.carrier.card : ℂ)⁻¹*(T.carrier.card : ℂ)⁻¹*
        ((S.carrier∩T.carrier).card : ℂ)*(2 : ℂ)^n := by
  rw [average,average,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    S.trace_sum_product T hopp]
  simp only [smul_eq_mul]
  ring

end SignedGroup

/-- The actual intersection cardinality is determined by the squared overlap
of normalized stabilizer states, without a symplectic dimension assumption. -/
theorem overlap_cardinality (S T : SignedGroup n)
    (hS : S.carrier.card=2^n) (hT : T.carrier.card=2^n)
    (v w : Bits n → ℂ) (hnv : IsNormalized v) (hnw : IsNormalized w)
    (hv : ∀P∈S.carrier,P.mulVec v=v) (hw : ∀Q∈T.carrier,Q.mulVec w=w)
    (hvw : overlap v w ≠ 0) :
    (Complex.normSq (overlap v w) : ℂ) =
      ((S.carrier∩T.carrier).card : ℂ)/(2 : ℂ)^n := by
  have hopp : ∀P∈S.carrier,∀Q∈T.carrier,P≠ -Q := by
    intro P hP Q hQ
    exact no_opposite_of_overlap hvw (S.hermitian P hP) (hv P hP) (hw Q hQ)
  have h := S.average_overlap T hopp
  rw [average_eq_density S hS v hnv hv,average_eq_density T hT w hnw hw,
    trace_density_product,hS,hT] at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [h]
  field_simp

end AmplitudeNorm.CompactStabilizer
