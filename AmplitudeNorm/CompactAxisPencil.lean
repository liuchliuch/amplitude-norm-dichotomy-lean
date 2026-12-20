import AmplitudeNorm.ProjectiveGrid
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # The nonharmonic four-point pencil test

All projective hypotheses below are literal invertible changes of homogeneous
coordinates. No physical resource or closure conclusion enters the definition.
-/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open ProjectiveGrid

variable {K : Type*} [Field K]

abbrev TwoMatrix (K : Type*) := Matrix (Fin 2) (Fin 2) K

def bracket (v w : K × K) : K := v.1 * w.2 - w.1 * v.2

def pencil (A B : TwoMatrix K) (v : K × K) : TwoMatrix K := v.1 • A + v.2 • B

def Diagonal (M : TwoMatrix K) : Prop := M 0 1 = 0 ∧ M 1 0 = 0

def Antidiagonal (M : TwoMatrix K) : Prop := M 0 0 = 0 ∧ M 1 1 = 0

def InThreeLoci (M : TwoMatrix K) : Prop := M.det = 0 ∨ Diagonal M ∨ Antidiagonal M

def coordinateMap (M : TwoMatrix K) (v : K × K) : K × K :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- The four rays admit an ordering and an invertible projective change of
coordinates taking them to `[1:0], [0:1], [1:1], [1:-1]`. The indices are
required to be pairwise distinct, hence exhaust the four-element set. -/
def ProjectivelyHarmonic (E : Fin 4 → K × K) : Prop :=
  ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
  ∃ M : TwoMatrix K, M.det ≠ 0 ∧
    bracket (coordinateMap M (E i)) (1, 0) = 0 ∧
    bracket (coordinateMap M (E j)) (0, 1) = 0 ∧
    bracket (coordinateMap M (E k)) (1, 1) = 0 ∧
    bracket (coordinateMap M (E l)) (1, -1) = 0

@[simp] theorem bracket_self (v : K × K) : bracket v v = 0 := by simp [bracket]

theorem bracket_ne_zero_iff (v w : K × K) : bracket v w ≠ 0 ↔ DistinctRays v w :=
  sub_ne_zero

theorem bracket_swap (v w : K × K) : bracket v w = -bracket w v := by
  unfold bracket; ring

theorem distinct_symm {v w : K × K} (h : DistinctRays v w) : DistinctRays w v :=
  Ne.symm h

theorem distinct_nonzero_left {v w : K × K} (h : DistinctRays v w) : NonzeroRay v := by
  by_contra hn
  simp only [NonzeroRay, not_or, not_not] at hn
  exact h (by simp [hn.1, hn.2])

theorem linear_zero_of_two (a b : K) (v w : K × K) (h : DistinctRays v w)
    (hv : v.1 * a + v.2 * b = 0) (hw : w.1 * a + w.2 * b = 0) : a = 0 ∧ b = 0 := by
  have hd := (bracket_ne_zero_iff v w).mpr h
  constructor
  · apply (mul_eq_zero.mp (show bracket v w * a = 0 by
      unfold bracket; linear_combination w.2 * hv - v.2 * hw)).resolve_left hd
  · apply (mul_eq_zero.mp (show bracket v w * b = 0 by
      unfold bracket; linear_combination v.1 * hw - w.1 * hv)).resolve_left hd

theorem diagonal_of_two (A B : TwoMatrix K) (v w : K × K) (h : DistinctRays v w)
    (hv : Diagonal (pencil A B v)) (hw : Diagonal (pencil A B w)) :
    ∀ u, Diagonal (pencil A B u) := by
  have h₁ := linear_zero_of_two (A 0 1) (B 0 1) v w h hv.1 hw.1
  have h₂ := linear_zero_of_two (A 1 0) (B 1 0) v w h hv.2 hw.2
  intro u
  simp [Diagonal, pencil, h₁.1, h₁.2, h₂.1, h₂.2]

theorem antidiagonal_of_two (A B : TwoMatrix K) (v w : K × K) (h : DistinctRays v w)
    (hv : Antidiagonal (pencil A B v)) (hw : Antidiagonal (pencil A B w)) :
    ∀ u, Antidiagonal (pencil A B u) := by
  have h₁ := linear_zero_of_two (A 0 0) (B 0 0) v w h hv.1 hw.1
  have h₂ := linear_zero_of_two (A 1 1) (B 1 1) v w h hv.2 hw.2
  intro u
  simp [Antidiagonal, pencil, h₁.1, h₁.2, h₂.1, h₂.2]

theorem singular_of_three (A B : TwoMatrix K) (v w u : K × K)
    (hvw : DistinctRays v w) (hvu : DistinctRays v u) (hwu : DistinctRays w u)
    (hv : (pencil A B v).det = 0) (hw : (pencil A B w).det = 0)
    (hu : (pencil A B u).det = 0) : ∀ x, (pencil A B x).det = 0 := by
  classical
  let c : Fin 3 → K := ![A.det,
    A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0, B.det]
  have he (x : K × K) : binaryEval 2 c x = (pencil A B x).det := by
    simp [binaryEval, Fin.sum_univ_succ, c, Matrix.det_fin_two, pencil]
    ring
  have hvw' : v ≠ w := by intro heq; subst w; exact hvw rfl
  have hvu' : v ≠ u := by intro heq; subst u; exact hvu rfl
  have hwu' : w ≠ u := by intro heq; subst u; exact hwu rfl
  have hc : c = 0 := by
    apply binary_coeff_zero_of_ray_grid 2 c {v,w,u}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact distinct_nonzero_left hvw
      · exact distinct_nonzero_left (distinct_symm hvw)
      · exact distinct_nonzero_left (distinct_symm hvu)
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact False.elim (hxy rfl) | exact hvw | exact hvu | exact hwu |
        exact distinct_symm hvw | exact distinct_symm hvu | exact distinct_symm hwu
    · simp [hvw', hvu', hwu']
    · intro x hx
      rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  intro x
  rw [← he, hc]
  simp [binaryEval]

/-- The bracket form of the harmonic cross-ratio provides an actual invertible
coordinate change, rather than a predicate defined using the pencil theorem. -/
theorem harmonic_of_bracket_relation (E : Fin 4 → K × K)
    (hd : ∀ i j, i ≠ j → DistinctRays (E i) (E j))
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hh : bracket (E k) (E j) * bracket (E i) (E l) +
      bracket (E l) (E j) * bracket (E i) (E k) = 0) : ProjectivelyHarmonic E := by
  let p := E i
  let q := E j
  let r := E k
  let M : TwoMatrix K := !![bracket p r * q.2, -bracket p r * q.1;
    -bracket r q * p.2, bracket r q * p.1]
  have hpq : bracket p q ≠ 0 := (bracket_ne_zero_iff _ _).mpr (hd i j hij)
  have hpr : bracket p r ≠ 0 := (bracket_ne_zero_iff _ _).mpr (hd i k hik)
  have hrq : bracket r q ≠ 0 := (bracket_ne_zero_iff _ _).mpr (hd k j hjk.symm)
  refine ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,?_,?_,?_,?_,?_⟩
  · have hm : M.det = bracket p r * bracket r q * bracket p q := by
      simp [M, Matrix.det_fin_two, bracket]; ring
    rw [hm]
    exact mul_ne_zero (mul_ne_zero hpr hrq) hpq
  · simp [coordinateMap, M, p, bracket]; ring
  · simp [coordinateMap, M, q, bracket]; ring
  · simp [coordinateMap, M, p, q, r, bracket]; ring
  · simp only [coordinateMap, M, bracket] at ⊢
    dsimp [p,q,r]
    dsimp [bracket] at hh
    linear_combination -hh

theorem pencil_coordinate_identity (A B : TwoMatrix K) (p q v : K × K) :
    bracket p q • pencil A B v =
      bracket v q • pencil A B p + bracket p v • pencil A B q := by
  ext i j
  simp [pencil, bracket]
  ring

theorem det_diagonal_antidiagonal (D F : TwoMatrix K)
    (hD : Diagonal D) (hF : Antidiagonal F) (s t : K) :
    (s • D + t • F).det = s ^ 2 * D.det + t ^ 2 * F.det := by
  simp [Matrix.det_fin_two, hD.1, hD.2, hF.1, hF.2]
  ring

theorem pencil_det_coordinate_identity (A B : TwoMatrix K) (p q v : K × K)
    (hp : Diagonal (pencil A B p)) (hq : Antidiagonal (pencil A B q)) :
    bracket p q ^ 2 * (pencil A B v).det =
      bracket v q ^ 2 * (pencil A B p).det + bracket p v ^ 2 * (pencil A B q).det := by
  have h := congrArg Matrix.det (pencil_coordinate_identity A B p q v)
  rw [det_diagonal_antidiagonal _ _ hp hq] at h
  simpa [Matrix.det_smul] using h

/-- In the only remaining distribution, two singular members together with
an invertible diagonal and antidiagonal member force harmonic cross-ratio. -/
theorem bracket_relation_of_mixed_pencil (A B : TwoMatrix K) (p q r u : K × K)
    (hpq : DistinctRays p q) (hru : DistinctRays r u)
    (hp : Diagonal (pencil A B p)) (hq : Antidiagonal (pencil A B q))
    (hpdet : (pencil A B p).det ≠ 0)
    (hr : (pencil A B r).det = 0) (hu : (pencil A B u).det = 0) :
    bracket r q * bracket p u + bracket u q * bracket p r = 0 := by
  have hr' := pencil_det_coordinate_identity A B p q r hp hq
  have hu' := pencil_det_coordinate_identity A B p q u hp hq
  rw [hr, mul_zero] at hr'
  rw [hu, mul_zero] at hu'
  have hz : (pencil A B p).det *
      (bracket r q * bracket p u - bracket u q * bracket p r) *
      (bracket r q * bracket p u + bracket u q * bracket p r) = 0 := by
    linear_combination - bracket p u ^ 2 * hr' + bracket p r ^ 2 * hu'
  have he : bracket r q * bracket p u - bracket u q * bracket p r =
      bracket p q * bracket r u := by unfold bracket; ring
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero hpdet (mul_ne_zero ((bracket_ne_zero_iff p q).mpr hpq)
      ((bracket_ne_zero_iff r u).mpr hru)))

theorem bracket_coordinateMap (M : TwoMatrix K) (v w : K × K) :
    bracket (coordinateMap M v) (coordinateMap M w) = M.det * bracket v w := by
  simp [bracket, coordinateMap, Matrix.det_fin_two]
  ring

theorem bracket_relation_of_coordinateMap (M : TwoMatrix K) (hM : M.det ≠ 0)
    (p q r u : K × K)
    (hp : bracket (coordinateMap M p) (1,0) = 0)
    (hq : bracket (coordinateMap M q) (0,1) = 0)
    (hr : bracket (coordinateMap M r) (1,1) = 0)
    (hu : bracket (coordinateMap M u) (1,-1) = 0) :
    bracket r q * bracket p u + bracket u q * bracket p r = 0 := by
  have hp' : (coordinateMap M p).2 = 0 := by simpa [bracket] using hp
  have hq' : (coordinateMap M q).1 = 0 := by simpa [bracket] using hq
  have hr' : (coordinateMap M r).1 = (coordinateMap M r).2 := by
    simpa [bracket, sub_eq_zero] using hr
  have hu' : (coordinateMap M u).1 = -(coordinateMap M u).2 := by
    simp only [bracket, mul_neg, mul_one] at hu
    linear_combination -hu
  have hh : bracket (coordinateMap M r) (coordinateMap M q) *
      bracket (coordinateMap M p) (coordinateMap M u) +
      bracket (coordinateMap M u) (coordinateMap M q) *
      bracket (coordinateMap M p) (coordinateMap M r) = 0 := by
    simp [bracket, hp', hq', hr', hu']
    ring
  simp only [bracket_coordinateMap] at hh
  have he : M.det ^ 2 * (bracket r q * bracket p u + bracket u q * bracket p r) = 0 := by
    linear_combination hh
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hM)

/-- Exact homogeneous cross-ratio criterion for the unordered four-set. In
an affine chart the vanishing bracket expression says cross-ratio `-1`. -/
theorem projectivelyHarmonic_iff_bracket (E : Fin 4 → K × K)
    (hd : ∀ i j, i ≠ j → DistinctRays (E i) (E j)) :
    ProjectivelyHarmonic E ↔
      ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        bracket (E k) (E j) * bracket (E i) (E l) +
          bracket (E l) (E j) * bracket (E i) (E k) = 0 := by
  constructor
  · rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,hi,hj,hk,hl⟩
    exact ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,
      bracket_relation_of_coordinateMap M hM (E i) (E j) (E k) (E l) hi hj hk hl⟩
  · rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,hh⟩
    exact harmonic_of_bracket_relation E hd i j k l hij hik hil hjk hjl hkl hh

/-- Harmonicity is invariant under any invertible mathematical coordinate
change. This also transports the four-point obstruction to a common frame. -/
theorem projectivelyHarmonic_coordinateMap_iff (E : Fin 4 → K × K)
    (hd : ∀ i j, i ≠ j → DistinctRays (E i) (E j))
    (M : TwoMatrix K) (hM : M.det ≠ 0) :
    ProjectivelyHarmonic (fun i => coordinateMap M (E i)) ↔ ProjectivelyHarmonic E := by
  have hd' : ∀ i j, i ≠ j →
      DistinctRays (coordinateMap M (E i)) (coordinateMap M (E j)) := by
    intro i j hij
    apply (bracket_ne_zero_iff _ _).mp
    rw [bracket_coordinateMap]
    exact mul_ne_zero hM ((bracket_ne_zero_iff _ _).mpr (hd i j hij))
  rw [projectivelyHarmonic_iff_bracket _ hd', projectivelyHarmonic_iff_bracket _ hd]
  constructor
  · rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,hh⟩
    refine ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,?_⟩
    simp only [bracket_coordinateMap] at hh
    have hz : M.det ^ 2 * (bracket (E k) (E j) * bracket (E i) (E l) +
        bracket (E l) (E j) * bracket (E i) (E k)) = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hM)
  · rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,hh⟩
    refine ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,?_⟩
    simp only [bracket_coordinateMap]
    linear_combination M.det ^ 2 * hh

theorem bracket_coordinateMap_smul (M : TwoMatrix K) (c : K) (v w : K × K) :
    bracket (coordinateMap M (c • v)) w = c * bracket (coordinateMap M v) w := by
  simp [coordinateMap, bracket]
  ring

/-- Harmonicity does not depend on the nonzero normalization or phase of
any of the four representatives. -/
theorem projectivelyHarmonic_rescale_iff (E : Fin 4 → K × K)
    (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0) :
    ProjectivelyHarmonic (fun i => c i • E i) ↔ ProjectivelyHarmonic E := by
  constructor
  · rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,hi,hj,hk,hl⟩
    simp only [bracket_coordinateMap_smul] at hi hj hk hl
    exact ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,
      (mul_eq_zero.mp hi).resolve_left (hc i), (mul_eq_zero.mp hj).resolve_left (hc j),
      (mul_eq_zero.mp hk).resolve_left (hc k), (mul_eq_zero.mp hl).resolve_left (hc l)⟩
  · rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,hi,hj,hk,hl⟩
    refine ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,?_,?_,?_,?_⟩ <;>
      simp only [bracket_coordinateMap_smul,hi,hj,hk,hl,mul_zero]

theorem exists_nonzero_smul_of_same_ray (v w : K × K) (hv : NonzeroRay v) (hw : NonzeroRay w)
    (he : bracket v w = 0) : ∃ c : K, c ≠ 0 ∧ w = c • v := by
  have hs : ∃ c : K, w = c • v := by
    by_cases h0 : v.1 = 0
    · have h1 : v.2 ≠ 0 := hv.resolve_left (not_not.mpr h0)
      have hw0 : w.1 = 0 := by
        have h : w.1 * v.2 = 0 := by simpa [bracket,h0] using he
        exact (mul_eq_zero.mp h).resolve_right h1
      refine ⟨w.2 / v.2,?_⟩
      ext <;> simp [h0,hw0,h1]
    · refine ⟨w.1 / v.1,?_⟩
      ext
      · simp [h0]
      · simp only [Prod.smul_snd,smul_eq_mul]
        have h := sub_eq_zero.mp he
        field_simp
        linear_combination h
  obtain ⟨c,hc⟩ := hs
  refine ⟨c,?_,hc⟩
  intro hz
  rw [hz,zero_smul] at hc
  rcases hw with h | h <;> exact h (congrArg _ hc)

/-- The four-point test is a statement about rays, independently of their
chosen literal nonzero representatives. -/
theorem projectivelyHarmonic_same_rays_iff (E F : Fin 4 → K × K)
    (hE : ∀ i, NonzeroRay (E i)) (hF : ∀ i, NonzeroRay (F i))
    (he : ∀ i, bracket (E i) (F i) = 0) : ProjectivelyHarmonic E ↔ ProjectivelyHarmonic F := by
  choose c hc hs using fun i => exists_nonzero_smul_of_same_ray (E i) (F i) (hE i) (hF i) (he i)
  have hEq : F = fun i => c i • E i := funext hs
  rw [hEq]
  exact (projectivelyHarmonic_rescale_iff E c hc).symm

theorem bracket_smul_smul (c d : K) (v w : K × K) :
    bracket (c • v) (d • w) = (c*d) * bracket v w := by
  simp [bracket]
  ring

theorem distinctRays_of_same_rays (v w v' w' : K × K)
    (hv : NonzeroRay v) (hw : NonzeroRay w) (hv' : NonzeroRay v') (hw' : NonzeroRay w')
    (he : bracket v v' = 0) (hf : bracket w w' = 0) (hd : DistinctRays v w) :
    DistinctRays v' w' := by
  obtain ⟨c,hc,rfl⟩ := exists_nonzero_smul_of_same_ray v v' hv hv' he
  obtain ⟨d,hd',rfl⟩ := exists_nonzero_smul_of_same_ray w w' hw hw' hf
  apply (bracket_ne_zero_iff _ _).mp
  rw [bracket_smul_smul]
  exact mul_ne_zero (mul_ne_zero hc hd') ((bracket_ne_zero_iff _ _).mpr hd)

/-- The paper's nonharmonic four-point test, with the stronger conclusion
that one single locus contains the whole pencil. -/
theorem nonharmonic_four_point_pencil (E : Fin 4 → K × K)
    (hd : ∀ i j, i ≠ j → DistinctRays (E i) (E j))
    (hnh : ¬ ProjectivelyHarmonic E) (A B : TwoMatrix K)
    (hgood : ∀ i, InThreeLoci (pencil A B (E i))) :
    (∀ v, (pencil A B v).det = 0) ∨
      (∀ v, Diagonal (pencil A B v)) ∨ (∀ v, Antidiagonal (pencil A B v)) := by
  classical
  by_cases hs : ∀ v, (pencil A B v).det = 0
  · exact Or.inl hs
  by_cases hD : ∀ v, Diagonal (pencil A B v)
  · exact Or.inr (Or.inl hD)
  by_cases hF : ∀ v, Antidiagonal (pencil A B v)
  · exact Or.inr (Or.inr hF)
  exfalso
  have hss (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hi : (pencil A B (E i)).det = 0) (hj : (pencil A B (E j)).det = 0)
      (hk : (pencil A B (E k)).det = 0) : False :=
    hs (singular_of_three A B (E i) (E j) (E k)
      (hd i j hij) (hd i k hik) (hd j k hjk) hi hj hk)
  have hdd (i j : Fin 4) (hij : i ≠ j)
      (hi : Diagonal (pencil A B (E i))) (hj : Diagonal (pencil A B (E j))) : False :=
    hD (diagonal_of_two A B (E i) (E j) (hd i j hij) hi hj)
  have hff (i j : Fin 4) (hij : i ≠ j)
      (hi : Antidiagonal (pencil A B (E i))) (hj : Antidiagonal (pencil A B (E j))) : False :=
    hF (antidiagonal_of_two A B (E i) (E j) (hd i j hij) hi hj)
  have hm (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      (hi : Diagonal (pencil A B (E i))) (hj : Antidiagonal (pencil A B (E j)))
      (hk : (pencil A B (E k)).det = 0) (hl : (pencil A B (E l)).det = 0) : False := by
    have hi' : (pencil A B (E i)).det ≠ 0 := fun h => hss i k l hik hil hkl h hk hl
    exact hnh (harmonic_of_bracket_relation E hd i j k l hij hik hil hjk hjl hkl
      (bracket_relation_of_mixed_pencil A B (E i) (E j) (E k) (E l)
        (hd i j hij) (hd k l hkl) hi hj hi' hk hl))
  rcases hgood 0 with h0 | h0 | h0 <;>
    rcases hgood 1 with h1 | h1 | h1 <;>
    rcases hgood 2 with h2 | h2 | h2 <;>
    rcases hgood 3 with h3 | h3 | h3
  all_goals first
    | exact hss 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
    | exact hss 0 1 3 (by decide) (by decide) (by decide) h0 h1 h3
    | exact hss 0 2 3 (by decide) (by decide) (by decide) h0 h2 h3
    | exact hss 1 2 3 (by decide) (by decide) (by decide) h1 h2 h3
    | exact hdd 0 1 (by decide) h0 h1
    | exact hdd 0 2 (by decide) h0 h2
    | exact hdd 0 3 (by decide) h0 h3
    | exact hdd 1 2 (by decide) h1 h2
    | exact hdd 1 3 (by decide) h1 h3
    | exact hdd 2 3 (by decide) h2 h3
    | exact hff 0 1 (by decide) h0 h1
    | exact hff 0 2 (by decide) h0 h2
    | exact hff 0 3 (by decide) h0 h3
    | exact hff 1 2 (by decide) h1 h2
    | exact hff 1 3 (by decide) h1 h3
    | exact hff 2 3 (by decide) h2 h3
    | exact hm 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1 h2 h3
    | exact hm 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0 h2 h1 h3
    | exact hm 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0 h3 h1 h2
    | exact hm 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h0 h2 h3
    | exact hm 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h0 h3
    | exact hm 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h0 h2
    | exact hm 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h0 h1 h3
    | exact hm 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h1 h0 h3
    | exact hm 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h0 h1
    | exact hm 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h0 h1 h2
    | exact hm 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h1 h0 h2
    | exact hm 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h2 h0 h1

end AmplitudeNorm.CompactAxis
