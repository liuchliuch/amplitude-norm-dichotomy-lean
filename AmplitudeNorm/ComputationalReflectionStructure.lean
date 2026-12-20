import AmplitudeNorm.CompactPositiveProjection

/-! Flat complementary physical projectors force computational reflections to
be diagonal or fixed-point-free weighted permutations. Reflections themselves
are mathematical matrices, not new physical subtraction gates. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CompactFlatState CompactPositiveProjection CompactFlatUnary
open scoped BigOperators ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Diagonal (M : Matrix ι ι ℂ) : Prop := ∀ x y, x ≠ y → M x y=0

def reflection (P : Matrix ι ι ℂ) : Matrix ι ι ℂ := P+P-1

 theorem complementary_positive (P : Matrix ι ι ℂ) (hh : P.IsHermitian) (hi : P*P=P) :
    P.PosSemidef ∧ (1-P).PosSemidef := by
  constructor
  · have h := Matrix.posSemidef_conjTranspose_mul_self P
    simpa only [hh.eq,hi] using h
  · have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    have he : (1-P).conjTranspose*(1-P)=1-P := by
      simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh.eq]
      noncomm_ring [hi]
    rwa [he] at h

omit [Fintype ι] in
theorem reflection_hermitian (P : Matrix ι ι ℂ) (hh : P.IsHermitian) :
    (reflection P).IsHermitian := by
  change (P+P-1).conjTranspose=P+P-1
  simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,hh.eq]

 theorem reflection_square (P : Matrix ι ι ℂ) (hi : P*P=P) :
    reflection P * reflection P = 1 := by
  unfold reflection
  noncomm_ring [hi]

omit [Fintype ι] in
theorem diagonal_complement (P : Matrix ι ι ℂ) : Diagonal (1-P) ↔ Diagonal P := by
  constructor <;> intro h x y hxy <;> have hh := h x y hxy <;>
    simpa [Matrix.sub_apply,Matrix.one_apply,hxy] using hh

/-- A unit diagonal entry in a flat projection forces every row to be
computational. The complementary positive matrix supplies the zero rows. -/
theorem diagonal_of_entry_one (P : Matrix ι ι ℂ) (hp : P.PosSemidef)
    (hc : (1-P).PosSemidef) (hf : MatrixFlat P) {a : ι} (ha : P a a=1) :
    Diagonal P := by
  intro x y hxy
  by_cases hx : P x x=0
  · exact positive_row_zero P hp x hx y
  · have hxx : P x x=1 := nonneg_eq_of_normSq_eq hp.diag_nonneg (by norm_num)
      (by simpa only [ha] using hf x x a a hx (by rw [ha]; exact one_ne_zero))
    have hz : (1-P) x x=0 := by simp [Matrix.sub_apply,hxx]
    have hr := positive_row_zero (1-P) hc x hz y
    simpa [Matrix.sub_apply,Matrix.one_apply,hxy] using hr

/-- If both complementary projectors are flat and one is nondiagonal, every
computational diagonal equals one half. No trace or rank assumption is used. -/
theorem diagonal_half (P : Matrix ι ι ℂ) (hp : P.PosSemidef)
    (hc : (1-P).PosSemidef) (hf : MatrixFlat P) (hg : MatrixFlat (1-P))
    (hn : ¬Diagonal P) (x : ι) : P x x=(1/2 : ℂ) := by
  obtain ⟨a,b,hab,hpab⟩ : ∃ a b, a ≠ b ∧ P a b ≠ 0 := by
    by_contra h
    apply hn
    intro a b hab
    by_contra hpab
    exact h ⟨a,b,hab,hpab⟩
  have hcn : ¬Diagonal (1-P) := fun h => hn ((diagonal_complement P).mp h)
  have hx : P x x ≠ 0 := by
    intro hz
    apply hcn
    apply diagonal_of_entry_one (1-P) hc (by simpa using hp) hg (a := x)
    simp [Matrix.sub_apply,hz]
  have hy : (1-P) x x ≠ 0 := by
    intro hz
    have he : P x x=1 := (sub_eq_zero.mp (show 1-P x x=0 by simpa [Matrix.sub_apply] using hz)).symm
    exact hn (diagonal_of_entry_one P hp hc hf he)
  have hcab : (1-P) a b = -P a b := by simp [Matrix.sub_apply,hab]
  have hcne : (1-P) a b ≠ 0 := by simp [hcab,hpab]
  have hsame : P x x=(1-P) x x :=
    nonneg_eq_of_normSq_eq hp.diag_nonneg hc.diag_nonneg (by
      rw [hf x x a b hx hpab,hg x x a b hy hcne,hcab,Complex.normSq_neg])
  simp only [Matrix.sub_apply,Matrix.one_apply_eq] at hsame
  linear_combination (1/2 : ℂ) * hsame

 theorem reflection_diagonal_zero (P : Matrix ι ι ℂ) (hp : P.PosSemidef)
    (hc : (1-P).PosSemidef) (hf : MatrixFlat P) (hg : MatrixFlat (1-P))
    (hn : ¬Diagonal P) (x : ι) : reflection P x x=0 := by
  norm_num [reflection,Matrix.add_apply,Matrix.sub_apply,diagonal_half P hp hc hf hg hn x]

 theorem reflection_entry_normSq (P : Matrix ι ι ℂ) (hp : P.PosSemidef)
    (hc : (1-P).PosSemidef) (hf : MatrixFlat P) (hg : MatrixFlat (1-P))
    (hn : ¬Diagonal P) {x y : ι} (hxy : reflection P x y ≠ 0) :
    Complex.normSq (reflection P x y)=1 := by
  have hne : x ≠ y := by rintro rfl; exact hxy (reflection_diagonal_zero P hp hc hf hg hn x)
  have he : reflection P x y = 2*P x y := by
    simp [reflection,Matrix.sub_apply,Matrix.add_apply,hne]; ring
  have hpne : P x y ≠ 0 := by intro h; simp [he,h] at hxy
  have hhalf := diagonal_half P hp hc hf hg hn x
  have hx : P x x ≠ 0 := by rw [hhalf]; norm_num
  rw [he,Complex.normSq_mul,hf x y x x hpne hx,hhalf]
  norm_num [Complex.normSq_apply]


 theorem unitary_column_mass (M : Matrix ι ι ℂ) (hu : M.conjTranspose*M=1) (x : ι) :
    ∑ y, Complex.normSq (M y x)=1 := by
  apply Complex.ofReal_injective
  have h := congrArg (fun A : Matrix ι ι ℂ => A x x) hu
  simpa only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply_eq,Complex.ofReal_one] using h

 theorem unitary_unit_entries_sparse (M : Matrix ι ι ℂ) (hu : M.conjTranspose*M=1)
    (hm : ∀ x y, M y x ≠ 0 → Complex.normSq (M y x)=1)
    (x y z : ι) (hy : M y x ≠ 0) (hz : M z x ≠ 0) : y=z := by
  by_contra he
  have hs := unitary_column_mass M hu x
  have hle : ∑ k ∈ ({y,z} : Finset ι), Complex.normSq (M k x) ≤
      ∑ k, Complex.normSq (M k x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Complex.normSq_nonneg _)
  have htwo : (∑ k ∈ ({y,z} : Finset ι), Complex.normSq (M k x))=2 := by
    norm_num [he,hm x y hy,hm x z hz]
  rw [htwo,hs] at hle
  norm_num at hle

/-- The nondiagonal reflection is a fixed-point-free monomial involution,
with unit-modulus weights. -/
theorem reflection_monomial {n : ℕ} (P : QMatrix n) (hh : P.IsHermitian)
    (hi : P*P=P) (hf : MatrixFlat P) (hg : MatrixFlat (1-P)) (hn : ¬Diagonal P) :
    IsMonomial (reflection P) ∧
      (∀ x, reflection P x x=0) ∧
      (∀ x y, reflection P x y ≠ 0 → Complex.normSq (reflection P x y)=1) := by
  obtain ⟨hp,hc⟩ := complementary_positive P hh hi
  have hu : (reflection P).conjTranspose*reflection P=1 := by
    rw [(reflection_hermitian P hh).eq,reflection_square P hi]
  have hm : ∀ x y, reflection P x y ≠ 0 → Complex.normSq (reflection P x y)=1 :=
    fun x y h => reflection_entry_normSq P hp hc hf hg hn h
  refine ⟨?_,reflection_diagonal_zero P hp hc hf hg hn,hm⟩
  apply monomial_of_column_sparse (reflection P)
  · intro hd
    have h := congrArg Matrix.det hu
    simp [Matrix.det_mul,hd] at h
  · intro x y z hy hz
    exact unitary_unit_entries_sparse (reflection P) hu (fun x y => hm y x) x y z hy hz

/-- This first reflection-structure alternative already applies to actual
complementary gadget projectors under precisely the original hypotheses. -/
theorem physical_reflection_monomial {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (P C : Gadget (DaggerLibrary.library G) n n)
    (hC : C.matrix=1-P.matrix) (hh : P.matrix.IsHermitian) (hi : P.matrix*P.matrix=P.matrix) :
    Diagonal P.matrix ∨ (IsMonomial (reflection P.matrix) ∧
      (∀ x, reflection P.matrix x x=0) ∧
      (∀ x y, reflection P.matrix x y ≠ 0 → Complex.normSq (reflection P.matrix x y)=1)) := by
  by_cases hd : Diagonal P.matrix
  · exact Or.inl hd
  · exact Or.inr (reflection_monomial P.matrix hh hi (gadget_flat hcoh hf hn P)
      (by simpa only [hC] using gadget_flat hcoh hf hn C) hd)

end AmplitudeNorm.ComputationalReflection
