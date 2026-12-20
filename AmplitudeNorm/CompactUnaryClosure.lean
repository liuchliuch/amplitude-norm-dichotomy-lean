import AmplitudeNorm.DaggerLibrary
import AmplitudeNorm.PositiveUnaryWitness
import Mathlib.Analysis.Matrix.Order

/-! The compact hypothesis is transferred from the original forward library to
its actual adjoint-completed gadgets. Singular approximants are allowed; the
closed locus used in the argument is singular-or-scalar-Gram. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Fixed, continuous choice of the scalar of a scalar Gram matrix. -/
def gramMass {n : ℕ} (M : QMatrix n) : ℝ :=
  ∑ y, Complex.normSq (M y (fun _ => false))

theorem gramMass_nonneg {n : ℕ} (M : QMatrix n) : 0 ≤ gramMass M :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem gramMass_pos {n : ℕ} (M : QMatrix n) (hdet : M.det ≠ 0) : 0 < gramMass M := by
  have hx : ∃ y, M y (fun _ => false) ≠ 0 := by
    by_contra h
    push Not at h
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero _ h)
  obtain ⟨y, hy⟩ := hx
  apply Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
  exact ⟨y, Finset.mem_univ _, Complex.normSq_pos.mpr hy⟩

theorem gramMass_eq_of_scalarUnitary {n : ℕ} (M : QMatrix n)
    (h : IsScalarUnitary M) : M.conjTranspose * M = (gramMass M : ℂ) • 1 := by
  obtain ⟨c, hc, he⟩ := h
  have hp := congrArg (fun A : QMatrix n => A (fun _ => false) (fun _ => false)) he
  have hec : (gramMass M : ℂ) = (c : ℂ) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, gramMass, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self, Complex.star_def] using hp
  rwa [hec]

/-- This is an algebraic closed locus, not an added physical constructor. -/
def ScalarGram {n : ℕ} (M : QMatrix n) : Prop :=
  M.conjTranspose * M = (gramMass M : ℂ) • 1

theorem scalarUnitary_iff_scalarGram {n : ℕ} (M : QMatrix n) (hd : M.det ≠ 0) :
    IsScalarUnitary M ↔ ScalarGram M :=
  ⟨gramMass_eq_of_scalarUnitary M, fun h => ⟨gramMass M, gramMass_pos M hd, h⟩⟩

theorem continuous_gramMass (n : ℕ) : Continuous (gramMass : QMatrix n → ℝ) := by
  unfold gramMass
  fun_prop

theorem isClosed_scalarGram (n : ℕ) : IsClosed {M : QMatrix n | ScalarGram M} := by
  apply isClosed_eq
  · fun_prop
  · exact (Complex.continuous_ofReal.comp (continuous_gramMass n)).smul continuous_const

theorem isClosed_singular_or_scalarGram (n : ℕ) :
    IsClosed {M : QMatrix n | M.det = 0 ∨ ScalarGram M} :=
  (isClosed_eq (by fun_prop) continuous_const).union (isClosed_scalarGram n)

/-- Absence of an invertible nonscalar forward unary passes to actual gadgets
in Γ = G ∪ G†, using the same-width forward closure, including possible
singular approximants. No inverse is added to the forward model. -/
theorem dagger_scalarUnitary {G : Library} (hG : ¬ G.HasUnaryFilter)
    (T : Gadget (DaggerLibrary.library G) 1 1) (hd : T.matrix.det ≠ 0) :
    IsScalarUnitary T.matrix := by
  apply (scalarUnitary_iff_scalarGram T.matrix hd).mpr
  have hsub : Set.range (fun C : Circuit G T.width =>
      ((DaggerLibrary.signedGadget T).realize C).matrix) ⊆
      {M : QMatrix 1 | M.det = 0 ∨ ScalarGram M} := by
    rintro _ ⟨C, rfl⟩
    by_cases hd' : ((DaggerLibrary.signedGadget T).realize C).matrix.det = 0
    · exact Or.inl hd'
    · apply Or.inr
      apply gramMass_eq_of_scalarUnitary
      by_contra hn
      exact hG ⟨_, hd', hn⟩
  have hc := (closure_minimal hsub (isClosed_singular_or_scalarGram 1))
    (DaggerLibrary.gadget_mem_forward_closure T)
  exact hc.resolve_left hd

/-- A positive scalar-unitary matrix is a positive scalar identity. This
uses uniqueness of the positive square root, not a chosen eigenbasis. -/
theorem positive_scalarUnitary {n : ℕ} (M : QMatrix n) (hp : M.PosSemidef)
    (h : IsScalarUnitary M) : ∃ c : ℝ, 0 < c ∧ M = (c : ℂ) • 1 := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, ?_⟩
  apply (CFC.mul_self_eq_mul_self_iff M ((Real.sqrt c : ℂ) • 1)
    hp.nonneg (Matrix.PosSemidef.one.smul (R := ℂ)
      (show (0 : ℂ) ≤ (Real.sqrt c : ℂ) by exact_mod_cast Real.sqrt_nonneg c)).nonneg).mp
  have he' : M * M = (c : ℂ) • 1 := by simpa only [hp.isHermitian.eq] using he
  rw [he']
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  congr 1
  exact_mod_cast (Real.mul_self_sqrt hc.le).symm

/-- Every full-rank actual positive unary in the adjoint completion is scalar,
derived from precisely the original forward hypothesis. -/
theorem dagger_positive_scalar {G : Library} (hG : ¬ G.HasUnaryFilter)
    (T : Gadget (DaggerLibrary.library G) 1 1)
    (hp : T.matrix.PosSemidef) (hd : T.matrix.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ T.matrix = (c : ℂ) • 1 :=
  positive_scalarUnitary T.matrix hp (dagger_scalarUnitary hG T hd)

end AmplitudeNorm.CompactUnary
