import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic

/-! Agreement of separately commuting ordered orthogonal projection families.
No cross-family commutativity is assumed. The index type need not be finite. -/
noncomputable section
namespace AmplitudeNorm.OrderedProjectionRecovery
open scoped InnerProductSpace
variable {𝕜 E I : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The intersection of the kernels of the differences. -/
def agreement (a b : I → E →ₗ[𝕜] E) : Submodule 𝕜 E :=
  ⨅ i, LinearMap.ker (a i - b i)

@[simp] theorem mem_agreement (a b : I → E →ₗ[𝕜] E) (v : E) :
    v ∈ agreement a b ↔ ∀ i, a i v = b i v := by
  simp [agreement, LinearMap.mem_ker, sub_eq_zero]

private theorem quadratic_commuting (p q : E →ₗ[𝕜] E)
    (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (hqq : q * q = q) (hpq : p * q = q * p) (v : E) :
    inner 𝕜 (q v) (p (q v)) = inner 𝕜 (p v) (q v) := by
  have hc : p (q v) = q (p v) := congrArg (fun t : E →ₗ[𝕜] E => t v) hpq
  have hi : q (q v) = q v := congrArg (fun t : E →ₗ[𝕜] E => t v) hqq
  rw [hc, ← hq, hi, hq, ← hc, ← hp]

/-- Invariance of the agreement space. Order is expressed by the two absorption
identities, equivalent to range inclusion for orthogonal projections. -/
theorem invariant (a b : I → E →ₗ[𝕜] E)
    (ha : ∀ i, (a i).IsSymmetric) (hb : ∀ i, (b i).IsSymmetric)
    (haa : ∀ i, a i * a i = a i) (hbb : ∀ i, b i * b i = b i)
    (hab : ∀ i, a i * b i = b i) (hba : ∀ i, b i * a i = b i)
    (hca : ∀ i j, a i * a j = a j * a i)
    (hcb : ∀ i j, b i * b j = b j * b i)
    (j : I) (v : E) (hv : v ∈ agreement a b) :
    a j v ∈ agreement a b ∧ b j v ∈ agreement a b := by
  have he := (mem_agreement a b v).mp hv
  have hmain : a j v ∈ agreement a b := by
    apply (mem_agreement a b _).mpr
    intro i
    let p := a i - b i
    have hs : p.IsSymmetric := (ha i).sub (hb i)
    have hi : p * p = p := by
      dsimp [p]
      rw [sub_mul, mul_sub, mul_sub, haa, hab, hba, hbb]
      abel
    have hii (w : E) : p (p w) = p w := congrArg (fun t : E →ₗ[𝕜] E => t w) hi
    have hz : inner 𝕜 (p (a j v)) (p (a j v)) = 0 := by
      rw [hs, hii]
      change inner 𝕜 (a j v) (a i (a j v) - b i (a j v)) = 0
      rw [inner_sub_right, quadratic_commuting (a i) (a j) (ha i) (ha j) (haa j) (hca i j)]
      rw [he j, quadratic_commuting (b i) (b j) (hb i) (hb j) (hbb j) (hcb i j), he i, sub_self]
    exact sub_eq_zero.mp ((inner_self_eq_zero.mp hz) : a i (a j v) - b i (a j v) = 0)
  exact ⟨hmain, he j ▸ hmain⟩

/-- A symmetric map preserving a subspace also preserves its orthogonal complement. -/
theorem orthogonal_invariant (p : E →ₗ[𝕜] E) (hp : p.IsSymmetric)
    (K : Submodule 𝕜 E) (hK : ∀ v ∈ K, p v ∈ K) :
    ∀ v ∈ Kᗮ, p v ∈ Kᗮ := by
  intro v hv
  apply (K.mem_orthogonal _).mpr
  intro u hu
  rw [← hp]
  exact (K.mem_orthogonal _).mp hv (p u) (hK u hu)

/-- Algebraic data of two separately commuting ordered orthogonal projection families. -/
structure OrderedFamilies (a b : I → E →ₗ[𝕜] E) : Prop where
  symmetric_a : ∀ i, (a i).IsSymmetric
  symmetric_b : ∀ i, (b i).IsSymmetric
  square_a : ∀ i, a i * a i = a i
  square_b : ∀ i, b i * b i = b i
  absorb_ab : ∀ i, a i * b i = b i
  absorb_ba : ∀ i, b i * a i = b i
  commute_a : ∀ i j, a i * a j = a j * a i
  commute_b : ∀ i j, b i * b j = b j * b i

/-- Projection order as range inclusion implies absorption. -/
theorem absorption_of_range_le (a b : E →ₗ[𝕜] E)
    (haa : a * a = a) (hle : LinearMap.range b ≤ LinearMap.range a) :
    a * b = b := by
  apply LinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := hle (LinearMap.mem_range_self b v)
  change a (b v) = b v
  rw [← hw]
  exact congrArg (fun t : E →ₗ[𝕜] E => t w) haa

/-- Symmetry supplies reverse absorption; no cross-family commutation premise. -/
theorem reverse_absorption (a b : E →ₗ[𝕜] E)
    (ha : a.IsSymmetric) (hb : b.IsSymmetric) (hab : a * b = b) :
    b * a = b := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right 𝕜
  intro w
  change inner 𝕜 (b (a v)) w = inner 𝕜 (b v) w
  rw [hb, ha, hb]
  exact congrArg (inner 𝕜 v) (congrArg (fun t : E →ₗ[𝕜] E => t w) hab)

/-- The ordered-family certificate from the usual order on projection ranges. -/
theorem orderedFamilies_of_range_le (a b : I → E →ₗ[𝕜] E)
    (ha : ∀ i, (a i).IsSymmetric) (hb : ∀ i, (b i).IsSymmetric)
    (haa : ∀ i, a i * a i = a i) (hbb : ∀ i, b i * b i = b i)
    (hle : ∀ i, LinearMap.range (b i) ≤ LinearMap.range (a i))
    (hca : ∀ i j, a i * a j = a j * a i)
    (hcb : ∀ i j, b i * b j = b j * b i) : OrderedFamilies a b := by
  have hab (i : I) := absorption_of_range_le (a i) (b i) (haa i) (hle i)
  exact ⟨ha, hb, haa, hbb, hab,
    fun i => reverse_absorption (a i) (b i) (ha i) (hb i) (hab i), hca, hcb⟩

namespace OrderedFamilies
variable {a b : I → E →ₗ[𝕜] E} (h : OrderedFamilies a b)
include h

theorem invariant_a (j : I) : ∀ v ∈ agreement a b, a j v ∈ agreement a b :=
  fun v hv => (invariant a b h.symmetric_a h.symmetric_b h.square_a h.square_b
    h.absorb_ab h.absorb_ba h.commute_a h.commute_b j v hv).1

theorem invariant_b (j : I) : ∀ v ∈ agreement a b, b j v ∈ agreement a b :=
  fun v hv => (invariant a b h.symmetric_a h.symmetric_b h.square_a h.square_b
    h.absorb_ab h.absorb_ba h.commute_a h.commute_b j v hv).2

/-- Both the agreement space and its orthogonal complement are invariant. -/
theorem reducing (j : I) :
    (∀ v ∈ agreement a b, a j v ∈ agreement a b) ∧
    (∀ v ∈ (agreement a b)ᗮ, a j v ∈ (agreement a b)ᗮ) ∧
    (∀ v ∈ agreement a b, b j v ∈ agreement a b) ∧
    (∀ v ∈ (agreement a b)ᗮ, b j v ∈ (agreement a b)ᗮ) :=
  ⟨h.invariant_a j, orthogonal_invariant _ (h.symmetric_a j) _ (h.invariant_a j),
    h.invariant_b j, orthogonal_invariant _ (h.symmetric_b j) _ (h.invariant_b j)⟩

/-- The actual common restricted operator on the agreement subspace. -/
def restrict (j : I) : agreement a b →ₗ[𝕜] agreement a b :=
  (a j).restrict (h.invariant_a j)

@[simp] theorem restrict_apply (j : I) (v : agreement a b) :
    (h.restrict j v : E) = a j v := rfl

theorem restrict_eq_b (j : I) : h.restrict j = (b j).restrict (h.invariant_b j) := by
  ext v
  exact (mem_agreement a b v).mp v.property j

theorem restrict_symmetric (j : I) : (h.restrict j).IsSymmetric :=
  (h.symmetric_a j).restrict_invariant (h.invariant_a j)

theorem restrict_square (j : I) : h.restrict j * h.restrict j = h.restrict j := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg (fun t : E →ₗ[𝕜] E => t (v : E)) (h.square_a j)

theorem restrict_commute (i j : I) :
    h.restrict i * h.restrict j = h.restrict j * h.restrict i := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg (fun t : E →ₗ[𝕜] E => t (v : E)) (h.commute_a i j)

end OrderedFamilies

section Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Direct matrix interface. The sole order hypothesis `a i * b i = b i`
is range inclusion `range b_i ⊆ range a_i`; the reverse absorption identity
is derived by conjugate transpose, not assumed. -/
theorem matrix_orderedFamilies (a b : I → Matrix n n 𝕜)
    (ha : ∀ i, (a i).IsHermitian) (hb : ∀ i, (b i).IsHermitian)
    (haa : ∀ i, a i * a i = a i) (hbb : ∀ i, b i * b i = b i)
    (hab : ∀ i, a i * b i = b i)
    (hca : ∀ i j, a i * a j = a j * a i)
    (hcb : ∀ i j, b i * b j = b j * b i) :
    OrderedFamilies (fun i => (a i).toEuclideanLin) (fun i => (b i).toEuclideanLin) := by
  have hba (i : I) : b i * a i = b i := by
    have ht := congrArg Matrix.conjTranspose (hab i)
    simpa only [Matrix.conjTranspose_mul, (ha i).eq, (hb i).eq] using ht
  refine ⟨fun i => Matrix.isSymmetric_toEuclideanLin_iff.mpr (ha i),
    fun i => Matrix.isSymmetric_toEuclideanLin_iff.mpr (hb i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    simp only [Matrix.toEuclideanLin, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same]
  · rw [haa]
  · rw [hbb]
  · rw [hab]
  · rw [hba]
  · rw [hca]
  · rw [hcb]

end Matrix
end AmplitudeNorm.OrderedProjectionRecovery
