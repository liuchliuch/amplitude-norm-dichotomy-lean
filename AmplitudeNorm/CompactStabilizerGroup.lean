import AmplitudeNorm.CompactStabilizerPauli

/-! Genuine finite signed Pauli stabilizer groups and their projector averages.
The definition uses closure, Hermitian Paulis and cardinality, not a Clifford
orbit or a desired tensor-classification conclusion. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
open scoped ComplexOrder
variable {n : ℕ}

structure SignedGroup (n : ℕ) where
  carrier : Finset (QMatrix n)
  one_mem : 1 ∈ carrier
  mul_mem : ∀ P ∈ carrier, ∀ Q ∈ carrier, P*Q ∈ carrier
  pauli : ∀ P ∈ carrier, IsPauli P
  hermitian : ∀ P ∈ carrier, P.conjTranspose=P
  minus_one_not_mem : -(1 : QMatrix n) ∉ carrier

namespace SignedGroup

theorem square (S : SignedGroup n) {P : QMatrix n} (hP : P ∈ S.carrier) : P*P=1 :=
  hermitian_square (S.pauli P hP) (S.hermitian P hP)

theorem commute (S : SignedGroup n) {P Q : QMatrix n}
    (hP : P ∈ S.carrier) (hQ : Q ∈ S.carrier) : P*Q=Q*P := by
  have hh := S.hermitian (P*Q) (S.mul_mem P hP Q hQ)
  simpa only [Matrix.conjTranspose_mul,S.hermitian P hP,S.hermitian Q hQ] using hh.symm

theorem card_pos (S : SignedGroup n) : 0 < S.carrier.card :=
  Finset.card_pos.mpr ⟨1,S.one_mem⟩

def average (S : SignedGroup n) : QMatrix n :=
  (S.carrier.card : ℂ)⁻¹ • ∑ P ∈ S.carrier, P

theorem mul_sum (S : SignedGroup n) {P : QMatrix n} (hP : P ∈ S.carrier) :
    P*(∑ Q ∈ S.carrier,Q) = ∑ Q ∈ S.carrier,Q := by
  classical
  rw [Matrix.mul_sum]
  apply Finset.sum_bij (fun Q _ => P*Q)
  · intro Q hQ; exact S.mul_mem P hP Q hQ
  · intro Q hQ R hR he
    have h := congrArg (P * ·) he
    simpa only [← Matrix.mul_assoc,S.square hP,Matrix.one_mul] using h
  · intro Q hQ
    refine ⟨P*Q,S.mul_mem P hP Q hQ,?_⟩
    rw [← Matrix.mul_assoc,S.square hP,Matrix.one_mul]
  · intros; rfl

theorem average_hermitian (S : SignedGroup n) : S.average.conjTranspose=S.average := by
  unfold average
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum]
  have hc : star ((S.carrier.card : ℂ)⁻¹)=(S.carrier.card : ℂ)⁻¹ := by simp
  rw [hc]
  congr 1
  exact Finset.sum_congr rfl (fun P hP => S.hermitian P hP)

theorem average_idempotent (S : SignedGroup n) : S.average*S.average=S.average := by
  have hc : (S.carrier.card : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt S.card_pos
  unfold average
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.sum_mul]
  have he : (∑ P ∈ S.carrier, P*(∑ Q ∈ S.carrier,Q)) = ∑ _P ∈ S.carrier,(∑ Q ∈ S.carrier,Q) :=
    Finset.sum_congr rfl (fun P hP => S.mul_sum hP)
  rw [he]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ S.carrier.card]
  rw [smul_smul]
  congr 1
  field_simp

theorem trace_member (S : SignedGroup n) {P : QMatrix n} (hP : P ∈ S.carrier) :
    P.trace = if P=1 then (2 : ℂ)^n else 0 := by
  classical
  by_cases hp : P=1
  · subst P; simp [Matrix.trace_one,Fintype.card_fun]
  · rw [if_neg hp]
    exact trace_hermitian_pauli (S.pauli P hP) (S.hermitian P hP) hp
      (fun h => S.minus_one_not_mem (h ▸ hP))

theorem average_trace (S : SignedGroup n) :
    S.average.trace = (S.carrier.card : ℂ)⁻¹ * (2 : ℂ)^n := by
  classical
  unfold average
  rw [Matrix.trace_smul,Matrix.trace_sum]
  have he : (∑ P ∈ S.carrier, P.trace) = ∑ P ∈ S.carrier,if P=1 then (2 : ℂ)^n else 0 :=
    Finset.sum_congr rfl (fun P hP => S.trace_member hP)
  rw [he]
  simp [S.one_mem]

theorem average_fixes (S : SignedGroup n) (v : Bits n → ℂ)
    (hv : ∀ P ∈ S.carrier, P.mulVec v=v) : S.average.mulVec v=v := by
  have hc : (S.carrier.card : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt S.card_pos
  unfold average
  rw [Matrix.smul_mulVec,Matrix.sum_mulVec]
  have hs : (∑ P ∈ S.carrier,P.mulVec v) = S.carrier.card • v := by
    calc
      _ = ∑ _P ∈ S.carrier,v := Finset.sum_congr rfl hv
      _ = _ := by simp
  rw [hs]
  rw [← Nat.cast_smul_eq_nsmul ℂ S.carrier.card v]
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul]

end SignedGroup

def density (v : Bits n → ℂ) : QMatrix n := Matrix.vecMulVec v (star v)

def IsStabilizerState (v : Bits n → ℂ) : Prop :=
  IsNormalized v ∧ ∃ S : SignedGroup n, S.carrier.card=2^n ∧
    ∀ P ∈ S.carrier, P.mulVec v=v

theorem density_hermitian (v : Bits n → ℂ) : (density v).conjTranspose=density v := by
  simp [density,Matrix.conjTranspose_vecMulVec]

theorem density_trace (v : Bits n → ℂ) (hv : IsNormalized v) : (density v).trace=1 := by
  rw [density,Matrix.trace_vecMulVec]
  change (∑ i, v i * star (v i))=1
  have he : (∑ i, v i * star (v i)) = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm,Complex.normSq_eq_conj_mul_self]
    rfl
  rw [he,hv]
  rfl

theorem density_idempotent (v : Bits n → ℂ) (hv : IsNormalized v) : density v*density v=density v := by
  have he : star v ⬝ᵥ v = 1 := by
    have h := density_trace v hv
    simpa only [density,Matrix.trace_vecMulVec,dotProduct_comm] using h
  unfold density
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mulVec,he]
  simp

/-- A maximal finite signed Pauli group has exactly the asserted rank-one
projector. The proof uses a zero Frobenius norm, not an unproved dimension bound. -/
theorem average_eq_density (S : SignedGroup n) (hcard : S.carrier.card=2^n)
    (v : Bits n → ℂ) (hn : IsNormalized v) (hv : ∀ P ∈ S.carrier,P.mulVec v=v) :
    S.average=density v := by
  have hj : S.average*density v=density v := by
    rw [density,Matrix.mul_vecMulVec,S.average_fixes v hv]
  have hk : density v*S.average=density v := by
    have h := congrArg Matrix.conjTranspose hj
    simpa only [Matrix.conjTranspose_mul,S.average_hermitian,density_hermitian] using h
  have ht : S.average.trace=1 := by
    rw [S.average_trace,hcard,Nat.cast_pow,Nat.cast_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  have he : (S.average-density v).conjTranspose*(S.average-density v)=S.average-density v := by
    rw [Matrix.conjTranspose_sub,S.average_hermitian,density_hermitian]
    noncomm_ring [S.average_idempotent,hj,hk,density_idempotent v hn]
  have hz : (S.average-density v)=0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [he,Matrix.trace_sub,ht,density_trace v hn,sub_self]
  exact sub_eq_zero.mp hz

end AmplitudeNorm.CompactStabilizer
