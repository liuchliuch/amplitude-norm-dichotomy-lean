import AmplitudeNorm.CoherentMeasurementRecoveryResidual
import AmplitudeNorm.RetainedVariableTransport

/-! Exact regrouping of one homogeneous coordinate pair. Remaining variables
are coefficient polynomials, including an optional free input. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial

variable {R : Type*} [CommRing R]

def binaryExponent (d : ℕ) (k : Fin (d+1)) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => if b then k.val else d-k.val)

@[simp] theorem binaryExponent_false (d : ℕ) (k : Fin (d+1)) :
    binaryExponent d k false = d-k.val := by simp [binaryExponent]
@[simp] theorem binaryExponent_true (d : ℕ) (k : Fin (d+1)) :
    binaryExponent d k true = k.val := by simp [binaryExponent]

theorem binaryExponent_injective (d : ℕ) : Function.Injective (binaryExponent d) := by
  intro i j h
  apply Fin.ext
  simpa using congrArg (fun a => a true) h

theorem binaryExponent_exists (d : ℕ) (a : Bool →₀ ℕ)
    (ha : a false + a true = d) : ∃ k : Fin (d+1), binaryExponent d k = a := by
  refine ⟨⟨a true, by omega⟩, ?_⟩
  ext b
  cases b <;> simp only [binaryExponent_false, binaryExponent_true]
  · omega

/-- Exact finite coefficient expansion of any homogeneous binary polynomial,
valid over a ring of residual polynomials as well as over the base field. -/
theorem binary_polynomial_reconstruction (d : ℕ) (Q : MvPolynomial Bool R)
    (hh : ∀ a ∈ Q.support, a false + a true = d) :
    Q = ∑ k : Fin (d+1), monomial (binaryExponent d k) (Q.coeff (binaryExponent d k)) := by
  classical
  ext a
  simp only [coeff_sum, coeff_monomial]
  by_cases ha : ∃ k : Fin (d+1), binaryExponent d k = a
  · obtain ⟨k, rfl⟩ := ha
    simp [binaryExponent_injective d |>.eq_iff]
  · have hz : Q.coeff a = 0 := by
      apply notMem_support_iff.mp
      intro hm
      exact ha (binaryExponent_exists d a (hh a hm))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    simp [show binaryExponent d k ≠ a from fun h => ha ⟨k, h⟩]

variable {σ : Type*}

/-- Regroup the currently measured pair, leaving every variable σ symbolic. -/
def regroupPair (P : MvPolynomial (Bool ⊕ σ) ℂ) : MvPolynomial Bool (MvPolynomial σ ℂ) :=
  sumAlgEquiv ℂ Bool σ P

def pairCoefficients (d : ℕ) (P : MvPolynomial (Bool ⊕ σ) ℂ) :
    Fin (d+1) → MvPolynomial σ ℂ := fun k => (regroupPair P).coeff (binaryExponent d k)

/-- Homogeneity is transported from original monomials, not assumed after
regrouping. -/
theorem regroupPair_homogeneous (P : MvPolynomial (Bool ⊕ σ) ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = d) :
    ∀ a ∈ (regroupPair P).support, a false + a true = d := by
  intro a ha
  obtain ⟨b, hb⟩ : ∃ b, ((regroupPair P).coeff a).coeff b ≠ 0 := by
    by_contra h
    push Not at h
    apply mem_support_iff.mp ha
    ext b
    simpa using h b
  change ((sumAlgEquiv ℂ Bool σ P).coeff a).coeff b ≠ 0 at hb
  rw [RetainedVariableTransport.coeff_coeff_sumAlgEquiv] at hb
  simpa using hh (a.sumElim b) (mem_support_iff.mpr hb)

/-- A nonzero original homogeneous witness produces a nonzero residual
coefficient array automatically. -/
theorem pairCoefficients_ne_zero (P : MvPolynomial (Bool ⊕ σ) ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = d)
    (hP : P ≠ 0) : pairCoefficients d P ≠ 0 := by
  intro hc
  have hQ : regroupPair P = 0 := by
    rw [binary_polynomial_reconstruction d _ (regroupPair_homogeneous P d hh)]
    apply Finset.sum_eq_zero
    intro k hk
    have h := congrFun hc k
    change (regroupPair P).coeff (binaryExponent d k) = 0 at h
    rw [h, monomial_zero]
  apply hP
  apply (sumAlgEquiv ℂ Bool σ).injective
  simpa [regroupPair] using hQ

/-- Specialize only the measured pair after exact variable regrouping. -/
def specializePair (P : MvPolynomial (Bool ⊕ σ) ℂ) (v : ℂ × ℂ) : MvPolynomial σ ℂ :=
  eval₂ (RingHom.id _) (fun b => C (if b then v.2 else v.1)) (regroupPair P)

/-- Specialization is exactly the residual form used by finite-exception
selection, rather than an unrelated coefficient witness. -/
theorem specializePair_eq_residual (P : MvPolynomial (Bool ⊕ σ) ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = d)
    (v : ℂ × ℂ) : specializePair P v = residualBinaryForm d (pairCoefficients d P) v := by
  unfold specializePair
  rw [binary_polynomial_reconstruction d _ (regroupPair_homogeneous P d hh)]
  simp only [eval₂_sum, eval₂_monomial, RingHom.id_apply, residualBinaryForm,
    pairCoefficients]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_bool]
  simp only [binaryExponent_true, binaryExponent_false, ite_true, ite_false]
  rw [← map_pow, ← map_pow, ← map_mul]
  congr 1
  exact mul_comm _ _

/-- Any original nonzero homogeneous witness has only finitely many bad pair
specializations, with no values chosen for σ. -/
theorem finite_zero_specializePair (S : Set (ℂ × ℂ))
    (hnz : ∀ v ∈ S, ProjectiveGrid.NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ProjectiveGrid.DistinctRays v w)
    (P : MvPolynomial (Bool ⊕ σ) ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = d)
    (hP : P ≠ 0) : {v ∈ S | specializePair P v = 0}.Finite := by
  simpa only [specializePair_eq_residual P d hh] using
    finite_zero_residual_polynomials S hnz hdist d (pairCoefficients d P)
      (pairCoefficients_ne_zero P d hh hP)

/-- Every surviving residual monomial comes from an original monomial.
This gives exact homogeneous-degree preservation for every untouched pair. -/
theorem specializePair_preserves_pair_degree
    (P : MvPolynomial (Bool ⊕ σ) ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = d)
    (x y : σ) (D : ℕ)
    (hxy : ∀ a ∈ P.support, a (Sum.inr x) + a (Sum.inr y) = D)
    (v : ℂ × ℂ) :
    ∀ b ∈ (specializePair P v).support, b x + b y = D := by
  intro b hb
  have hn := mem_support_iff.mp hb
  rw [specializePair_eq_residual P d hh, coeff_residualBinaryForm] at hn
  unfold ProjectiveGrid.binaryEval at hn
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hc : ((pairCoefficients d P k).coeff b) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hk)
  change ((sumAlgEquiv ℂ Bool σ P).coeff (binaryExponent d k)).coeff b ≠ 0 at hc
  rw [RetainedVariableTransport.coeff_coeff_sumAlgEquiv] at hc
  simpa using hxy ((binaryExponent d k).sumElim b) (mem_support_iff.mpr hc)

end AmplitudeNorm.CoherentMeasurementRecovery
