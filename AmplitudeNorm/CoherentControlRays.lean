import AmplitudeNorm.CompactUnaryRays
import Mathlib.Analysis.Matrix.PosDef

/-! A filter produces infinitely many physically preparable rays. All iterates
are literal compositions in the dagger library. The spectral basis is used only
in the proof and is never added to the physical gate set. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

abbrev UnaryState := Matrix (Bits 1) (Bits 0) ℂ

/-- Two homogeneous coordinates, without selecting a projective chart. -/
def coordinates (v : UnaryState) : ℂ × ℂ :=
  (v (fun _ => false) Fin.elim0, v (fun _ => true) Fin.elim0)

/-- Mathematical changes of coordinates preserve the alternating determinant. -/
theorem coordinates_wedge_mul (W : QMatrix 1) (v w : UnaryState) :
    (coordinates (W * v)).1 * (coordinates (W * w)).2 -
      (coordinates (W * w)).1 * (coordinates (W * v)).2 =
    W.det * ((coordinates v).1 * (coordinates w).2 -
      (coordinates w).1 * (coordinates v).2) := by
  simp only [coordinates, Matrix.mul_apply, unary_sum, unary_det]
  ring

theorem distinct_coordinates_mul (W : QMatrix 1) (hW : W.det ≠ 0)
    (v w : UnaryState) (h : ProjectiveGrid.DistinctRays (coordinates v) (coordinates w)) :
    ProjectiveGrid.DistinctRays (coordinates (W * v)) (coordinates (W * w)) := by
  unfold ProjectiveGrid.DistinctRays at h ⊢
  exact sub_ne_zero.mp (by rw [coordinates_wedge_mul]; exact mul_ne_zero hW (sub_ne_zero.mpr h))

/-- Three distinct rays cannot all be coordinate eigenrays. -/
theorem exists_nonaxis_of_three (v : Fin 3 → ℂ × ℂ)
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (v i) (v j))) :
    ∃ i, (v i).1 ≠ 0 ∧ (v i).2 ≠ 0 := by
  by_contra h
  push Not at h
  have h01 := hd (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hd (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hd (show (1 : Fin 3) ≠ 2 by decide)
  unfold ProjectiveGrid.DistinctRays at h01 h02 h12
  by_cases h0 : (v 0).1 = 0
  · have h1 : (v 1).1 ≠ 0 := by intro h1; exact h01 (by simp [h0, h1])
    have h2 : (v 2).1 ≠ 0 := by intro h2; exact h02 (by simp [h0, h2])
    exact h12 (by simp [h 1 h1, h 2 h2])
  · have z0 := h 0 h0
    have h1 : (v 1).1 = 0 := by
      by_contra h1
      exact h01 (by simp [z0, h 1 h1])
    have h2 : (v 2).1 = 0 := by
      by_contra h2
      exact h02 (by simp [z0, h 2 h2])
    exact h12 (by simp [h1, h2])

/-- Literal forward iteration; no linear combination or inverse is a constructor. -/
def iterateState {G : Library} (P : Gadget G 1 1) (S : Gadget G 0 1) :
    ℕ → Gadget G 0 1
  | 0 => S
  | n + 1 => GadgetComposition.compose (iterateState P S n) P

theorem iterateState_matrix {G : Library} (P : Gadget G 1 1) (S : Gadget G 0 1)
    (n : ℕ) : (iterateState P S n).matrix = P.matrix ^ n * S.matrix := by
  induction n with
  | zero => simp [iterateState]
  | succ n ih =>
    rw [iterateState, GadgetComposition.compose_matrix, ih, pow_succ']
    exact (Matrix.mul_assoc _ _ _).symm

/-- A positive definite unary with a nonscalar Gram has two distinct positive
spectral values. The unitary below is only a coordinate certificate. -/
theorem filter_spectral_data {G : Library} (T : Gadget G 1 1)
    (hd : T.matrix.det ≠ 0) (hn : ¬ IsScalarUnitary T.matrix) :
    ∃ W : QMatrix 1, ∃ a b : ℝ,
      W.conjTranspose * W = 1 ∧ W * W.conjTranspose = 1 ∧
      0 < a ∧ 0 < b ∧ a ≠ b ∧
      W * (T.matrix.conjTranspose * T.matrix) =
        Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * W := by
  let P := T.matrix.conjTranspose * T.matrix
  have hp : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hpd : P.det ≠ 0 := by
    dsimp only [P]
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr hd) hd
  let U := hp.isHermitian.eigenvectorUnitary
  let a := hp.isHermitian.eigenvalues (fun _ => false)
  let b := hp.isHermitian.eigenvalues (fun _ => true)
  have heig (x : Bits 1) : 0 < hp.isHermitian.eigenvalues x := by
    have hx : (hp.isHermitian.eigenvalues x : ℂ) ≠ 0 := by
      intro hz
      apply hpd
      rw [hp.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ x) hz
    exact lt_of_le_of_ne (hp.eigenvalues_nonneg x) (by exact_mod_cast Ne.symm hx)
  have heu : (U : QMatrix 1).conjTranspose * U = 1 := Unitary.coe_star_mul_self U
  have hue : (U : QMatrix 1) * (U : QMatrix 1).conjTranspose = 1 := Unitary.coe_mul_star_self U
  have hdiag : (U : QMatrix 1).conjTranspose * P * U =
      Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) := by
    have hs := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply] at hs
    convert hs using 1
    congr 1
    funext x
    have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
    change ((if x 0 then b else a : ℝ) : ℂ) = (hp.isHermitian.eigenvalues x : ℂ)
    cases h : x 0
    · have he : x = fun _ => false := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
      rw [he]
      rfl
    · have he : x = fun _ => true := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
      rw [he]
      rfl
  have hab : a ≠ b := by
    intro hab
    have hdscalar : Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) =
        (a : ℂ) • 1 := by
      ext y x
      simp [← hab, Matrix.diagonal_apply, Matrix.one_apply]
    have hP : P = (a : ℂ) • 1 := by
      have he := congrArg (fun M : QMatrix 1 => (U : QMatrix 1) * M *
        (U : QMatrix 1).conjTranspose) (hdiag.trans hdscalar)
      simp only [← Matrix.mul_assoc, hue, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul] at he
      simpa only [Matrix.mul_assoc, hue, Matrix.mul_one] using he
    exact hn ⟨a, heig _, hP⟩
  refine ⟨(U : QMatrix 1).conjTranspose, a, b, ?_, ?_, heig _, heig _, hab, ?_⟩
  · simpa using hue
  · simpa using heu
  · have he := congrArg (fun M : QMatrix 1 => M * (U : QMatrix 1).conjTranspose) hdiag
    simpa [Matrix.mul_assoc, hue] using he

/-- Coordinate evaluation of the physical powers in a diagonalizing frame. -/
theorem framed_iterateState {G : Library} (P : Gadget G 1 1) (S : Gadget G 0 1)
    (W : QMatrix 1) (d : Bits 1 → ℂ)
    (hW : W * P.matrix = Matrix.diagonal d * W) (n : ℕ) (x : Bits 1) (z : Bits 0) :
    (W * (iterateState P S n).matrix) x z = d x ^ n * (W * S.matrix) x z := by
  induction n with
  | zero => simp [iterateState]
  | succ n ih =>
    have he : W * (iterateState P S (n + 1)).matrix =
        Matrix.diagonal d * (W * (iterateState P S n).matrix) := by
      rw [iterateState, GadgetComposition.compose_matrix, ← Matrix.mul_assoc, hW,
        Matrix.mul_assoc]
    rw [he, Matrix.diagonal_mul, ih, pow_succ']
    ring

/-- An unequal positive spectral ratio gives pairwise distinct projective powers. -/
theorem positive_diagonal_orbit_distinct (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (v : ℂ × ℂ) (h₀ : v.1 ≠ 0) (h₁ : v.2 ≠ 0)
    {m n : ℕ} (hmn : m ≠ n) :
    ProjectiveGrid.DistinctRays (((a : ℂ)^m * v.1), ((b : ℂ)^m * v.2))
      (((a : ℂ)^n * v.1), ((b : ℂ)^n * v.2)) := by
  intro he
  have hc : (a : ℂ)^m * (b : ℂ)^n = (a : ℂ)^n * (b : ℂ)^m := by
    apply mul_right_cancel₀ (mul_ne_zero h₀ h₁)
    dsimp only at he
    linear_combination he
  have hr : a^m * b^n = a^n * b^m := by exact_mod_cast hc
  have hpow : (a/b)^m = (a/b)^n := by
    rw [div_pow, div_pow]
    exact (div_eq_div_iff (pow_ne_zero _ (ne_of_gt hb))
      (pow_ne_zero _ (ne_of_gt hb))).mpr hr
  have hn1 : a/b ≠ 1 := by
    intro h
    exact hab ((div_eq_one_iff_eq (ne_of_gt hb)).mp h)
  exact hmn (pow_right_injective₀ (div_pos ha hb) hn1 hpow)

/-- Any diagonalizing frame supplies a genuinely iterated infinite ray family
once the seed avoids its two eigenrays. -/
theorem iterateState_distinct {G : Library} (P : Gadget G 1 1) (S : Gadget G 0 1)
    (W : QMatrix 1) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hW : W * P.matrix =
      Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * W)
    (h₀ : (coordinates (W * S.matrix)).1 ≠ 0)
    (h₁ : (coordinates (W * S.matrix)).2 ≠ 0) :
    Pairwise (fun m n => ProjectiveGrid.DistinctRays
      (coordinates (iterateState P S m).matrix) (coordinates (iterateState P S n).matrix)) := by
  intro m n hmn he
  have hf := positive_diagonal_orbit_distinct a b ha hb hab
    (coordinates (W * S.matrix)) h₀ h₁ hmn
  have hm : coordinates (W * (iterateState P S m).matrix) =
      ((a : ℂ)^m * (coordinates (W * S.matrix)).1,
       (b : ℂ)^m * (coordinates (W * S.matrix)).2) := by
    ext <;> simp only [coordinates, framed_iterateState P S W _ hW, Bool.false_eq_true,
      ↓reduceIte]
  have hn : coordinates (W * (iterateState P S n).matrix) =
      ((a : ℂ)^n * (coordinates (W * S.matrix)).1,
       (b : ℂ)^n * (coordinates (W * S.matrix)).2) := by
    ext <;> simp only [coordinates, framed_iterateState P S W _ hW, Bool.false_eq_true,
      ↓reduceIte]
  apply hf
  rw [← hm, ← hn]
  apply sub_eq_zero.mp
  rw [coordinates_wedge_mul]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr he)

/-- Coherence gives a third physically preparable ray. An invertible mathematical
frame cannot send all three to its two coordinate axes. -/
theorem exists_nonaxis_actual_state {G : Library} (hcoh : G.HasForwardCoherence)
    (W : QMatrix 1) (hW : W.det ≠ 0) :
    ∃ S : Gadget G 0 1,
      (coordinates (W * S.matrix)).1 ≠ 0 ∧ (coordinates (W * S.matrix)).2 ≠ 0 := by
  obtain ⟨S, h₀, h₁⟩ := hcoh
  let F : Fin 3 → Gadget G 0 1 :=
    ![LiveWireNetwork.prepare G (fun _ => false), LiveWireNetwork.prepare G (fun _ => true), S]
  have hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays
      (coordinates (F i).matrix) (coordinates (F j).matrix)) := by
    intro i j hij
    have hb : (fun _ : Fin 1 => false) ≠ (fun _ => true) := by decide
    have hbt : (fun _ : Fin 1 => true) ≠ (fun _ => false) := Ne.symm hb
    unfold ProjectiveGrid.DistinctRays
    fin_cases i <;> fin_cases j <;>
      simp_all [F, coordinates, LiveWireNetwork.prepare_matrix, hb, hbt] <;>
      first | exact Ne.symm h₀ | exact Ne.symm h₁
  obtain ⟨i, hi₀, hi₁⟩ := exists_nonaxis_of_three
    (fun i => coordinates (W * (F i).matrix))
    (fun i j hij => distinct_coordinates_mul W hW _ _ (hd hij))
  exact ⟨F i, hi₀, hi₁⟩

/-- From exactly the two original physical hypotheses, construct a countable
family of genuine finite dagger-library state gadgets on pairwise distinct rays.
Each individual state is in the same-boundary closure of original forward circuits. -/
theorem filter_coherence_infinite_actual_dagger_rays {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    ∃ F : ℕ → Gadget (DaggerLibrary.library G) 0 1,
      Pairwise (fun m n => ProjectiveGrid.DistinctRays
        (coordinates (F m).matrix) (coordinates (F n).matrix)) ∧
      (∀ n, (F n).matrix ≠ 0) ∧
      (∀ n, (F n).matrix ∈ closure (Set.range (fun S : Gadget G 0 1 => S.matrix))) := by
  obtain ⟨T, hdet, hns⟩ := hfilter
  obtain ⟨W, a, b, hleft, hright, ha, hb, hab, hdiag⟩ := filter_spectral_data T hdet hns
  have hW : W.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hleft).ne_zero
  obtain ⟨S, hs₀, hs₁⟩ := exists_nonaxis_actual_state hcoh W hW
  let P := gramGadget (DaggerLibrary.embedGadget T)
  let E := DaggerLibrary.embedGadget S
  have hP : W * P.matrix =
      Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * W := by
    simpa only [P, gramGadget_matrix, DaggerLibrary.embedGadget_matrix] using hdiag
  have hE₀ : (coordinates (W * E.matrix)).1 ≠ 0 := by
    simpa only [E, DaggerLibrary.embedGadget_matrix] using hs₀
  have hE₁ : (coordinates (W * E.matrix)).2 ≠ 0 := by
    simpa only [E, DaggerLibrary.embedGadget_matrix] using hs₁
  have hd := iterateState_distinct P E W a b ha hb hab hP hE₀ hE₁
  refine ⟨iterateState P E, hd, ?_, ?_⟩
  · intro n hz
    have h := hd (show n ≠ n + 1 by omega)
    exact h (by simp [coordinates, hz])
  · intro n
    apply closure_mono ?_ (DaggerLibrary.gadget_mem_forward_closure (iterateState P E n))
    rintro _ ⟨C, rfl⟩
    exact ⟨_, rfl⟩

/-- Closed forward unary preparations have infinitely many projective charts.
This includes the point at infinity and does not assume any physical spectral
basis change, inverse, matrix sum, or partial trace. -/
theorem filter_coherence_infinite_forward_rays {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    ((fun v : UnaryState => ProjectiveGrid.chart (coordinates v)) ''
      (closure (Set.range (fun S : Gadget G 0 1 => S.matrix)) ∩ {v | v ≠ 0})).Infinite := by
  obtain ⟨F, hd, hn, hc⟩ := filter_coherence_infinite_actual_dagger_rays hfilter hcoh
  have hinj : Function.Injective (fun n => ProjectiveGrid.chart (coordinates (F n).matrix)) := by
    intro m n he
    by_contra hmn
    exact ProjectiveGrid.chart_ne_of_distinct _ _ (hd hmn) he
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨(F n).matrix, ⟨hc n, hn n⟩, rfl⟩

end AmplitudeNorm.CoherentControl
