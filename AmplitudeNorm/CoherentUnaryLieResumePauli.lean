import AmplitudeNorm.CompactUnaryAxisGeometry
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-! Real Pauli coordinates for actual matrix Lie subalgebras. These are
mathematical coordinate changes, not additional physical operations. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieResume
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Vector := Fin 3 → ℝ
abbrev UnaryMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The traceless Hermitian matrix `a · σ`. -/
def pauli (a : Vector) : UnaryMatrix :=
  !![(a 2 : ℂ), (a 0 : ℂ) - Complex.I * (a 1 : ℂ);
     (a 0 : ℂ) + Complex.I * (a 1 : ℂ), -(a 2 : ℂ)]

/-- The traceless skew-Hermitian matrix `i a · σ`. -/
def skewPauli (a : Vector) : UnaryMatrix := Complex.I • pauli a

@[simp] theorem pauli_zero : pauli 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

@[simp] theorem pauli_add (a b : Vector) : pauli (a+b) = pauli a + pauli b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

@[simp] theorem pauli_smul (r : ℝ) (a : Vector) : pauli (r • a) = r • pauli a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Complex.real_smul] <;> ring

@[simp] theorem skewPauli_zero : skewPauli 0 = 0 := by simp [skewPauli]
@[simp] theorem skewPauli_add (a b : Vector) : skewPauli (a+b) = skewPauli a + skewPauli b := by
  simp [skewPauli, smul_add]
@[simp] theorem skewPauli_smul (r : ℝ) (a : Vector) : skewPauli (r • a) = r • skewPauli a := by
  simp [skewPauli, smul_comm Complex.I r]

@[simp] theorem pauli_adjoint (a : Vector) : (pauli a).conjTranspose = pauli a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply, sub_eq_add_neg]

@[simp] theorem skewPauli_adjoint (a : Vector) :
    (skewPauli a).conjTranspose = -skewPauli a := by
  simp [skewPauli, Matrix.conjTranspose_smul]

@[simp] theorem pauli_trace (a : Vector) : (pauli a).trace = 0 := by
  simp [pauli, Matrix.trace, Fin.sum_univ_two]
@[simp] theorem skewPauli_trace (a : Vector) : (skewPauli a).trace = 0 := by
  simp [skewPauli, Matrix.trace_smul]

/-- The Hermitian--Hermitian Pauli commutator, with its real normalization. -/
theorem pauli_lie_pauli (a b : Vector) : ⁅pauli a,pauli b⁆ = (2 : ℝ) • skewPauli (a ⨯₃ b) := by
  change pauli a * pauli b - pauli b * pauli a = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, skewPauli, cross_apply, Complex.real_smul] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The skew--Hermitian Pauli commutator. -/
theorem skewPauli_lie_pauli (a b : Vector) :
    ⁅skewPauli a,pauli b⁆ = (-2 : ℝ) • pauli (a ⨯₃ b) := by
  change skewPauli a * pauli b - pauli b * skewPauli a = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, skewPauli, cross_apply, Complex.real_smul] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The skew--skew Pauli commutator. -/
theorem skewPauli_lie_skewPauli (a b : Vector) :
    ⁅skewPauli a,skewPauli b⁆ = (-2 : ℝ) • skewPauli (a ⨯₃ b) := by
  change skewPauli a * skewPauli b - skewPauli b * skewPauli a = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, skewPauli, cross_apply, Complex.real_smul] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Pauli coordinates as a real linear map. -/
def pauliLinear : Vector →ₗ[ℝ] UnaryMatrix where
  toFun := pauli
  map_add' := pauli_add
  map_smul' := pauli_smul

def skewPauliLinear : Vector →ₗ[ℝ] UnaryMatrix where
  toFun := skewPauli
  map_add' := skewPauli_add
  map_smul' := skewPauli_smul

/-- Skew-Hermitian and Hermitian directions of an actual real matrix Lie algebra. -/
def skewDirections (L : LieSubalgebra ℝ UnaryMatrix) : Submodule ℝ Vector :=
  L.toSubmodule.comap skewPauliLinear

def hermitianDirections (L : LieSubalgebra ℝ UnaryMatrix) : Submodule ℝ Vector :=
  L.toSubmodule.comap pauliLinear

@[simp] theorem mem_skewDirections (L : LieSubalgebra ℝ UnaryMatrix) (a : Vector) :
    a ∈ skewDirections L ↔ skewPauli a ∈ L := Iff.rfl
@[simp] theorem mem_hermitianDirections (L : LieSubalgebra ℝ UnaryMatrix) (a : Vector) :
    a ∈ hermitianDirections L ↔ pauli a ∈ L := Iff.rfl

/-- `K × K ⊆ K` follows from the real Lie bracket, not a classification assumption. -/
theorem skew_cross_skew (L : LieSubalgebra ℝ UnaryMatrix) {a b : Vector}
    (ha : a ∈ skewDirections L) (hb : b ∈ skewDirections L) :
    a ⨯₃ b ∈ skewDirections L := by
  have h := L.smul_mem (-1/2 : ℝ) (L.lie_mem ha hb)
  change (-1/2 : ℝ) • ⁅skewPauli a,skewPauli b⁆ ∈ L at h
  rw [skewPauli_lie_skewPauli, smul_smul] at h
  norm_num at h
  exact h

/-- `K × P ⊆ P`. -/
theorem skew_cross_hermitian (L : LieSubalgebra ℝ UnaryMatrix) {a b : Vector}
    (ha : a ∈ skewDirections L) (hb : b ∈ hermitianDirections L) :
    a ⨯₃ b ∈ hermitianDirections L := by
  have h := L.smul_mem (-1/2 : ℝ) (L.lie_mem ha hb)
  change (-1/2 : ℝ) • ⁅skewPauli a,pauli b⁆ ∈ L at h
  rw [skewPauli_lie_pauli, smul_smul] at h
  norm_num at h
  exact h

/-- `P × P ⊆ K`. -/
theorem hermitian_cross_hermitian (L : LieSubalgebra ℝ UnaryMatrix) {a b : Vector}
    (ha : a ∈ hermitianDirections L) (hb : b ∈ hermitianDirections L) :
    a ⨯₃ b ∈ skewDirections L := by
  have h := L.smul_mem (1/2 : ℝ) (L.lie_mem ha hb)
  change (1/2 : ℝ) • ⁅pauli a,pauli b⁆ ∈ L at h
  rw [pauli_lie_pauli, smul_smul] at h
  norm_num at h
  exact h

/-- The standard three-dimensional rotation representation is irreducible.
The proof uses only the vector triple-product identity. -/
theorem cross_invariant_eq_top (P : Submodule ℝ Vector)
    (hcross : ∀ a b : Vector, b ∈ P → a ⨯₃ b ∈ P)
    {p : Vector} (hp : p ∈ P) (hpn : p ≠ 0) : P = ⊤ := by
  have hn : p ⬝ᵥ p ≠ 0 := by
    intro h
    exact hpn (dotProduct_self_eq_zero.mp h)
  apply top_unique
  intro x hx
  have h := hcross p (x ⨯₃ p) (hcross x p hp)
  rw [cross_cross_eq_smul_sub_smul'] at h
  have hs := P.add_mem h (P.smul_mem (x ⬝ᵥ p) hp)
  rw [sub_add_cancel] at hs
  have hi := P.smul_mem ((p ⬝ᵥ p)⁻¹) hs
  simpa [smul_smul, inv_mul_cancel₀ hn] using hi

/-- The `K = ℝ³` branch: the Hermitian part is either zero or all of ℝ³. -/
theorem hermitianDirections_bot_or_top_of_skew_top
    (L : LieSubalgebra ℝ UnaryMatrix) (hK : skewDirections L = ⊤) :
    hermitianDirections L = ⊥ ∨ hermitianDirections L = ⊤ := by
  by_cases hP : hermitianDirections L = ⊥
  · exact Or.inl hP
  · right
    have hex : ∃ p ∈ hermitianDirections L, p ≠ (0 : Vector) := by
      by_contra! hall
      apply hP
      apply le_antisymm _ bot_le
      intro p hp
      exact (Submodule.mem_bot ℝ).mpr (hall p hp)
    obtain ⟨p,hp,hpn⟩ := hex
    apply cross_invariant_eq_top (hermitianDirections L) _ hp hpn
    intro a b hb
    exact skew_cross_hermitian L (by rw [hK]; trivial) hb

/-- Adjoint closure is stated for the actual matrices in the Lie algebra. -/
def AdjointStable (L : LieSubalgebra ℝ UnaryMatrix) : Prop :=
  ∀ M ∈ L, M.conjTranspose ∈ L

/-- Every traceless matrix has real skew-Hermitian and Hermitian Pauli coordinates. -/
theorem tracefree_pauli_decomposition (M : UnaryMatrix) (htr : M.trace = 0) :
    ∃ a b : Vector, M = skewPauli a + pauli b := by
  have ht : M 0 0 + M 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hre := congrArg Complex.re ht
  have him := congrArg Complex.im ht
  refine ⟨![(M 0 1).im/2 + (M 1 0).im/2,
    (M 0 1).re/2 - (M 1 0).re/2, (M 0 0).im],
    ![(M 0 1).re/2 + (M 1 0).re/2,
    (M 1 0).im/2 - (M 0 1).im/2, (M 0 0).re], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli, skewPauli, Complex.mul_re, Complex.mul_im] at * <;> linarith

/-- Adjoint stability gives both halves of the real Pauli decomposition. -/
theorem pauli_components_mem (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) {a b : Vector} (h : skewPauli a + pauli b ∈ L) :
    a ∈ skewDirections L ∧ b ∈ hermitianDirections L := by
  have hs : -skewPauli a + pauli b ∈ L := by
    simpa [Matrix.conjTranspose_add] using hstar _ h
  constructor
  · change skewPauli a ∈ L
    convert L.smul_mem (1/2 : ℝ) (L.sub_mem h hs) using 1; module
  · change pauli b ∈ L
    convert L.smul_mem (1/2 : ℝ) (L.add_mem h hs) using 1; module

/-- This is the paper's real vector-space splitting, with actual matrix membership. -/
theorem mem_iff_pauli_decomposition (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0) (M : UnaryMatrix) :
    M ∈ L ↔ ∃ a ∈ skewDirections L, ∃ b ∈ hermitianDirections L,
      M = skewPauli a + pauli b := by
  constructor
  · intro hM
    obtain ⟨a,b,he⟩ := tracefree_pauli_decomposition M (htr M hM)
    have hc := pauli_components_mem L hstar (he ▸ hM)
    exact ⟨a,hc.1,b,hc.2,he⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact L.add_mem ha hb

/-- In the compact branch, every Lie-algebra element is skew-Hermitian. -/
theorem skewHermitian_of_hermitianDirections_bot (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hP : hermitianDirections L = ⊥) {M : UnaryMatrix} (hM : M ∈ L) :
    M.conjTranspose = -M := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_iff_pauli_decomposition L hstar htr M).mp hM
  rw [hP, Submodule.mem_bot] at hb
  simp [hb]

/-- Full skew directions and a nonzero Hermitian direction generate every traceless matrix. -/
theorem all_tracefree_mem_of_skew_top (L : LieSubalgebra ℝ UnaryMatrix)
    (hK : skewDirections L = ⊤) {p : Vector}
    (hp : p ∈ hermitianDirections L) (hpn : p ≠ 0)
    (M : UnaryMatrix) (htr : M.trace = 0) : M ∈ L := by
  have hP : hermitianDirections L = ⊤ := by
    apply cross_invariant_eq_top (hermitianDirections L) _ hp hpn
    intro a b hb
    exact skew_cross_hermitian L (by rw [hK]; trivial) hb
  obtain ⟨a,b,rfl⟩ := tracefree_pauli_decomposition M htr
  exact L.add_mem (show a ∈ skewDirections L by rw [hK]; trivial)
    (show b ∈ hermitianDirections L by rw [hP]; trivial)

/-- Matrix-level `K = ℝ³` classification: the compact skew-Hermitian branch or
all of `sl(2,ℂ)`. This does not assume the desired classification. -/
theorem skew_top_matrix_dichotomy (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hK : skewDirections L = ⊤) :
    (∀ M ∈ L, M.conjTranspose = -M) ∨ (∀ M : UnaryMatrix, M.trace = 0 → M ∈ L) := by
  rcases hermitianDirections_bot_or_top_of_skew_top L hK with hP | hP
  · exact Or.inl (fun M hM => skewHermitian_of_hermitianDirections_bot L hstar htr hP hM)
  · right
    intro M hM
    obtain ⟨a,b,rfl⟩ := tracefree_pauli_decomposition M hM
    exact L.add_mem (show a ∈ skewDirections L by rw [hK]; trivial)
      (show b ∈ hermitianDirections L by rw [hP]; trivial)

/-- Two nonparallel vectors in a cross-product-closed real subspace already
span the whole Lie algebra of rotations. No dimension-classification axiom is used. -/
theorem cross_closed_eq_top_of_nonparallel (K : Submodule ℝ Vector)
    (hcross : ∀ a b : Vector, a ∈ K → b ∈ K → a ⨯₃ b ∈ K)
    {u v : Vector} (hu : u ∈ K) (hv : v ∈ K) (huv : u ⨯₃ v ≠ 0) : K = ⊤ := by
  let c := u ⨯₃ v
  have hc : c ∈ K := hcross u v hu hv
  have hn : c ⬝ᵥ c ≠ 0 := by
    intro h
    exact huv (dotProduct_self_eq_zero.mp h)
  apply top_unique
  intro x hx
  have hxc : x ⨯₃ c ∈ K := by
    rw [← cross_anticomm, cross_cross_eq_smul_sub_smul]
    exact K.neg_mem (K.sub_mem (K.smul_mem _ hv) (K.smul_mem _ hu))
  have h := hcross c (x ⨯₃ c) hc hxc
  rw [cross_cross_eq_smul_sub_smul'] at h
  have hs := K.add_mem h (K.smul_mem (x ⬝ᵥ c) hc)
  rw [sub_add_cancel] at hs
  have hi := K.smul_mem ((c ⬝ᵥ c)⁻¹) hs
  simpa [smul_smul, inv_mul_cancel₀ hn] using hi

/-- A subspace with vanishing pairwise cross products has at most one direction. -/
theorem bot_or_line_of_cross_zero (P : Submodule ℝ Vector)
    (hcross : ∀ a b : Vector, a ∈ P → b ∈ P → a ⨯₃ b = 0) :
    P = ⊥ ∨ ∃ n : Vector, n ≠ 0 ∧ P = Submodule.span ℝ {n} := by
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · right
    have hex : ∃ n ∈ P, n ≠ (0 : Vector) := by
      by_contra! hall
      apply hP
      apply le_antisymm _ bot_le
      intro n hn
      exact (Submodule.mem_bot ℝ).mpr (hall n hn)
    obtain ⟨n,hn,hn0⟩ := hex
    refine ⟨n,hn0,le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨r,hr⟩ := CompactUnary.exists_smul_of_cross_zero hn0 (hcross n x hn hx)
      exact Submodule.mem_span_singleton.mpr ⟨r,hr.symm⟩
    · exact Submodule.span_le.mpr (by simpa using hn)

/-- The compact Pauli part has dimension zero, one or three, in explicit subspace form. -/
theorem skewDirections_classification (L : LieSubalgebra ℝ UnaryMatrix) :
    skewDirections L = ⊥ ∨
      (∃ n : Vector, n ≠ 0 ∧ skewDirections L = Submodule.span ℝ {n}) ∨
      skewDirections L = ⊤ := by
  by_cases hK : skewDirections L = ⊤
  · exact Or.inr (Or.inr hK)
  have hz : ∀ a b : Vector, a ∈ skewDirections L → b ∈ skewDirections L → a ⨯₃ b = 0 := by
    intro a b ha hb
    by_contra hab
    exact hK (cross_closed_eq_top_of_nonparallel (skewDirections L)
      (fun _ _ hu hv => skew_cross_skew L hu hv) ha hb hab)
  exact (bot_or_line_of_cross_zero (skewDirections L) hz).imp_right Or.inl

/-- If the compact part vanishes, the Hermitian part is zero or one-dimensional. -/
theorem hermitianDirections_bot_or_line_of_skew_bot
    (L : LieSubalgebra ℝ UnaryMatrix) (hK : skewDirections L = ⊥) :
    hermitianDirections L = ⊥ ∨
      ∃ n : Vector, n ≠ 0 ∧ hermitianDirections L = Submodule.span ℝ {n} := by
  apply bot_or_line_of_cross_zero
  intro a b ha hb
  have h := hermitian_cross_hermitian L ha hb
  rwa [hK, Submodule.mem_bot] at h

end AmplitudeNorm.CoherentUnaryLieResume
