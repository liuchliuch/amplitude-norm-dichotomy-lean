import AmplitudeNorm.ComplexProjectivePerturbation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite selection of actual contracting maps

The conditional input is operator-block closure: each ideal affine block is in
the closure of the supplied family of actual, scalar-normalized block maps.
This is not an assumed atlas or compiler. Compactness constructs the finite net,
closure selects actual maps, and quantitative perturbation proves the atlas.
The bridge from PGL/SL closure of physical restrictions to this block closure,
and effective algebraic selection, are not asserted by this file.
-/
namespace AmplitudeNorm.FiniteContractingAtlas
open ComplexProjectivePerturbation

variable {K E A : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [NormedSpace ℝ E] [IsScalarTower ℝ K E] [FiniteDimensional ℝ E]

/-- Scalar, row, column and tail-operator blocks, with the product norm. -/
abbrev Blocks (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] :=
  K × (E →L[K] K) × E × (E →L[K] E)

noncomputable def ideal (a : E) : Blocks K E :=
  (1, 0, a, (1 / 4 : K) • ContinuousLinearMap.id K E)

noncomputable def map (b : Blocks K E) : E → E := action b.1 b.2.1 b.2.2.1 b.2.2.2

/-- A net genuinely constructed from compactness, with centers in the ball. -/
theorem finite_ball_net (R ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset E, (∀ a ∈ s, ‖a‖ ≤ R) ∧
      ∀ z, ‖z‖ ≤ R → ∃ a ∈ s, ‖z - a‖ < ε := by
  classical
  obtain ⟨t, hsub, hfin, hcover⟩ :=
    (isCompact_closedBall (0 : E) R).finite_cover_balls hε
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro a ha
    have := hsub (hfin.mem_toFinset.mp ha)
    simpa using this
  · intro z hz
    have hm : z ∈ Metric.closedBall (0 : E) R := by simpa using hz
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp (hcover hm)
    exact ⟨a, hfin.mem_toFinset.mpr ha, by simpa [dist_eq_norm] using hz⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ K E] [FiniteDimensional ℝ E] in
/-- Closure in the product of actual blocks gives all four numerical bounds. -/
theorem select_blocks (P : A → Blocks K E) {a : E}
    (hc : ideal (K := K) a ∈ closure (Set.range P)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : A, ‖(P p).1 - 1‖ ≤ δ ∧ ‖(P p).2.1‖ ≤ δ ∧
      ‖(P p).2.2.1 - a‖ ≤ δ ∧
      ‖(P p).2.2.2 - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ δ := by
  obtain ⟨b, ⟨p, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hc δ hδ
  have hd : dist (P p) (ideal (K := K) a) ≤ δ := by rw [dist_comm]; exact hb.le
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ideal, max_le_iff, sub_zero] at hd
  exact ⟨p, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-- Finite actual maps selected from block closure satisfy the full atlas.
The chosen labels are members of the original actual family `P`. -/
theorem finite_actual_atlas (P : A → Blocks K E) (R : ℝ) (hR : 0 < R)
    (hclosure : ∀ a, ‖a‖ ≤ R → ideal (K := K) a ∈ closure (Set.range P)) :
    ∃ (s : Finset E) (p : s → A),
      (∀ i : s, ‖(i : E)‖ ≤ R) ∧
      (∀ z, ‖z‖ ≤ R → ∃ i : s, ‖z - (i : E)‖ < R / 16) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → denominator (P (p i)).1 (P (p i)).2.1 z ≠ 0) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → ‖map (P (p i)) z‖ ≤ 3 * R) ∧
      (∀ i x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
        ‖map (P (p i)) x - map (P (p i)) y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖) ∧
      (∀ z, ‖z‖ ≤ R → ∃ i y, ‖y‖ ≤ R ∧ map (P (p i)) y = z) := by
  classical
  obtain ⟨s, hs, hnet⟩ := finite_ball_net (E := E) R (R / 16) (by positivity)
  obtain ⟨δ, hδ, hatlas⟩ := exists_atlas_radius (K := K) (E := E) (ι := s) R hR
  have hchoices (i : s) := select_blocks P (hclosure i (hs i i.property)) hδ
  choose p hp using hchoices
  have hn : ∀ z, ‖z‖ ≤ R → ∃ i : s, ‖z - (i : E)‖ < R / 16 := by
    intro z hz
    obtain ⟨a, ha, he⟩ := hnet z hz
    exact ⟨⟨a, ha⟩, he⟩
  have hnet' : ∀ z, ‖z‖ ≤ R → ∃ i : s, ‖z - (i : E)‖ ≤ R / 8 := by
    intro z hz
    obtain ⟨i, hi⟩ := hn z hz
    exact ⟨i, by linarith⟩
  have hall := hatlas (fun i : s => (i : E)) (fun i => (P (p i)).2.2.1)
    (fun i => (P (p i)).1) (fun i => (P (p i)).2.1) (fun i => (P (p i)).2.2.2)
    (fun i => hs i i.property) hnet' hp
  exact ⟨s, p, (fun i => hs i i.property), hn, hall⟩

omit [NormedAddCommGroup E] [NormedSpace K E] [NormedSpace ℝ E] [IsScalarTower ℝ K E] [FiniteDimensional ℝ E] in
/-- Relabeling a positive word preserves evaluation in the actual family. -/
theorem word_map_labels {ι : Type*} (p : ι → A) (g : A → E → E)
    (w : List ι) (z : E) :
    ContractingWords.word g (w.map p) z = ContractingWords.word (fun i => g (p i)) w z := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ContractingWords.word, ih]

/-- Block closure yields one fixed finite alphabet of actual maps that
approximates every target in the ball at every depth. No atlas is an input. -/
theorem finite_actual_words (P : A → Blocks K E) (R : ℝ) (hR : 0 < R)
    (hclosure : ∀ a, ‖a‖ ≤ R → ideal (K := K) a ∈ closure (Set.range P)) :
    ∃ alphabet : Finset A, ∀ k : ℕ, ∀ z : E, ‖z‖ ≤ R →
      ∃ w : List A, w.length = k ∧ (∀ i ∈ w, i ∈ alphabet) ∧
        (∀ v : List A, v.IsSuffix w → ‖ContractingWords.word (fun i => map (P i)) v 0‖ ≤ 3 * R) ∧
        ‖ContractingWords.word (fun i => map (P i)) w 0 - z‖ ≤ R * (1 / 3 : ℝ) ^ k := by
  classical
  obtain ⟨s, p, _, _, _, hinv, hlip, hcover⟩ := finite_actual_atlas P R hR hclosure
  let alphabet := Finset.univ.image p
  refine ⟨alphabet, ?_⟩
  intro k z hz
  obtain ⟨w, y, hw, hy, he, hforward, herr⟩ :=
    ContractingWords.positive_word_approximation
      (g := fun i : s => map (P (p i))) (B := {x | ‖x‖ ≤ R}) (B' := {x | ‖x‖ ≤ 3 * R})
      (R := R) (by intro x hx; dsimp at *; linarith)
      (by simpa using (show 0 ≤ 3 * R by positivity))
      (by intro x hx; exact hx) hinv hlip hcover k hz
  refine ⟨w.map p, by simpa using hw, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · intro v hv
    have hall : ∀ i ∈ v, i ∈ alphabet := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hv.subset hi)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hbounded : ∀ (l : List A), (∀ i ∈ l, i ∈ alphabet) →
        ‖ContractingWords.word (fun i => map (P i)) l 0‖ ≤ 3 * R := by
      intro l
      induction l with
      | nil => intro _; simpa [ContractingWords.word] using (show 0 ≤ 3 * R by positivity)
      | cons i l ih =>
        intro hh
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hh i (by simp))
        have ht := ih (fun b hb => hh b (by simp [hb]))
        simpa [ContractingWords.word, hj] using hinv j _ ht
    exact hbounded v hall
  · simpa [word_map_labels] using herr

omit [NormedSpace ℝ E] [IsScalarTower ℝ K E] [FiniteDimensional ℝ E] in
/-- A tighter block choice controls the actual center `g(0)`, without
requiring the ideal compactness-net centers to be algebraic. -/
theorem actual_center_bound (a : E) (b : Blocks K E) {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hhalf : η ≤ 1 / 2)
    (hsize : η * ((1 + 3 * R) * (1 + 2 * R)) ≤ R / 128)
    (ha : ‖a‖ ≤ R)
    (hb : ‖b.1 - 1‖ ≤ η ∧ ‖b.2.1‖ ≤ η ∧ ‖b.2.2.1 - a‖ ≤ η ∧
      ‖b.2.2.2 - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ η) :
    ‖map b 0 - a‖ ≤ R / 64 := by
  have hd : ‖denominator b.1 b.2.1 0 - 1‖ ≤ 1 / 2 := by
    simpa [denominator] using hb.1.trans hhalf
  obtain ⟨hn, hi⟩ := inverse_bounds hd
  have hz : ‖(0 : E)‖ ≤ 3 * R := by simp; positivity
  have he := residual_bound hR hη ha hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hz
  have hp := mul_le_mul hi he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have heq := error_eq a b.1 b.2.1 b.2.2.1 b.2.2.2 0 hn
  have herr : ‖error a b.1 b.2.1 b.2.2.1 b.2.2.2 0‖ ≤ R / 64 := by
    rw [heq, norm_smul]
    linarith
  simpa [error, reference, map] using herr

/-- Finite selection can use actual centers `g_i(0)` for all later comparisons:
they form an R/16-net, and any such comparison certifies a backward preimage
in the small ball. Ideal centers are used only in this existence proof. -/
theorem finite_actual_center_atlas (P : A → Blocks K E) (R : ℝ) (hR : 0 < R)
    (hclosure : ∀ a, ‖a‖ ≤ R → ideal (K := K) a ∈ closure (Set.range P)) :
    ∃ (s : Finset E) (p : s → A),
      (∀ z, ‖z‖ ≤ R → ∃ i : s, ‖z - map (P (p i)) 0‖ ≤ R / 16) ∧
      (∀ i z, ‖z - map (P (p i)) 0‖ ≤ R / 16 →
        ∃ y, ‖y‖ ≤ R ∧ map (P (p i)) y = z) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → denominator (P (p i)).1 (P (p i)).2.1 z ≠ 0) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → ‖map (P (p i)) z‖ ≤ 3 * R) ∧
      (∀ i x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
        ‖map (P (p i)) x - map (P (p i)) y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖) := by
  classical
  obtain ⟨s, hs, hnet⟩ := finite_ball_net (E := E) R (R / 32) (by positivity)
  obtain ⟨δ, hδ, hb⟩ := exists_block_radius (K := K) (E := E) R hR
  let T := (1 + 3 * R) * (1 + 2 * R)
  have hT : 0 < T := by dsimp [T]; positivity
  let η := min δ (min (1 / 2) ((R / 128) / T))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ := min_le_left _ _
  have hηhalf : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηsize : η * T ≤ R / 128 :=
    (le_div_iff₀ hT).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hchoices (i : s) := select_blocks P (hclosure i (hs i i.property)) hη
  choose p hp using hchoices
  have hpδ (i : s) := And.intro ((hp i).1.trans hηδ)
    (And.intro ((hp i).2.1.trans hηδ)
      (And.intro ((hp i).2.2.1.trans hηδ) ((hp i).2.2.2.trans hηδ)))
  have hbounds (i : s) := hb i (P (p i)).2.2.1 (P (p i)).1 (P (p i)).2.1
    (P (p i)).2.2.2 (hs i i.property) (hpδ i).1 (hpδ i).2.1
    (hpδ i).2.2.1 (hpδ i).2.2.2
  have hcent (i : s) : ‖map (P (p i)) 0 - (i : E)‖ ≤ R / 64 :=
    actual_center_bound (i : E) (P (p i)) hR.le hη.le hηhalf hηsize (hs i i.property) (hp i)
  refine ⟨s, p, ?_, ?_, fun i => (hbounds i).1, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, he⟩ := hnet z hz
    let i : s := ⟨a, ha⟩
    refine ⟨i, ?_⟩
    have ht := norm_sub_le_norm_sub_add_norm_sub z a (map (P (p i)) 0)
    have hc := hcent i
    rw [norm_sub_rev (a := map (P (p i)) 0)] at hc
    change ‖a - map (P (p i)) 0‖ ≤ R / 64 at hc
    linarith
  · intro i z hz
    have ht := norm_sub_le_norm_sub_add_norm_sub z (map (P (p i)) 0) (i : E)
    have hideal : ‖z - (i : E)‖ ≤ R / 8 := by linarith [hcent i]
    obtain ⟨y, hy, he⟩ := PerturbedAtlas.local_preimage (i : E)
      (error (i : E) (P (p i)).1 (P (p i)).2.1 (P (p i)).2.2.1 (P (p i)).2.2.2)
      R hR.le (hbounds i).2.1 (hbounds i).2.2 hideal
    refine ⟨y, by linarith, ?_⟩
    simpa only [map, action_eq_affine (i : E)] using he
  · intro i z hz
    simpa only [map, action_eq_affine (i : E)] using
      PerturbedAtlas.forward_bound (i : E)
        (error (i : E) (P (p i)).1 (P (p i)).2.1 (P (p i)).2.2.1 (P (p i)).2.2.2)
        R hR.le (hs i i.property) (hbounds i).2.1 hz
  · intro i x hx y hy
    simpa only [map, action_eq_affine (i : E)] using
      PerturbedAtlas.forward_contracts (i : E)
        (error (i : E) (P (p i)).1 (P (p i)).2.1 (P (p i)).2.2.1 (P (p i)).2.2.2)
        R (hbounds i).2.2 hx hy

/-- Strict actual-center net retaining the numerical margin needed for a rational selector. -/
theorem finite_actual_center_atlas_strict (P : A → Blocks K E) (R : ℝ) (hR : 0 < R)
    (hclosure : ∀ a, ‖a‖ ≤ R → ideal (K := K) a ∈ closure (Set.range P)) :
    ∃ (s : Finset E) (p : s → A),
      (∀ z, ‖z‖ ≤ R → ∃ i : s, ‖z - map (P (p i)) 0‖ < 3 * R / 64) ∧
      (∀ i z, ‖z - map (P (p i)) 0‖ ≤ R / 16 →
        ∃ y, ‖y‖ ≤ R ∧ map (P (p i)) y = z) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → denominator (P (p i)).1 (P (p i)).2.1 z ≠ 0) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → ‖map (P (p i)) z‖ ≤ 3 * R) ∧
      (∀ i x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
        ‖map (P (p i)) x - map (P (p i)) y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖) := by
  classical
  obtain ⟨s, hs, hnet⟩ := finite_ball_net (E := E) R (R / 32) (by positivity)
  obtain ⟨δ, hδ, hb⟩ := exists_block_radius (K := K) (E := E) R hR
  let T := (1 + 3 * R) * (1 + 2 * R)
  have hT : 0 < T := by dsimp [T]; positivity
  let η := min δ (min (1 / 2) ((R / 128) / T))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ := min_le_left _ _
  have hηhalf : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηsize : η * T ≤ R / 128 :=
    (le_div_iff₀ hT).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hchoices (i : s) := select_blocks P (hclosure i (hs i i.property)) hη
  choose p hp using hchoices
  have hpδ (i : s) := And.intro ((hp i).1.trans hηδ)
    (And.intro ((hp i).2.1.trans hηδ)
      (And.intro ((hp i).2.2.1.trans hηδ) ((hp i).2.2.2.trans hηδ)))
  have hbounds (i : s) := hb i (P (p i)).2.2.1 (P (p i)).1 (P (p i)).2.1
    (P (p i)).2.2.2 (hs i i.property) (hpδ i).1 (hpδ i).2.1
    (hpδ i).2.2.1 (hpδ i).2.2.2
  have hcent (i : s) : ‖map (P (p i)) 0 - (i : E)‖ ≤ R / 64 :=
    actual_center_bound (i : E) (P (p i)) hR.le hη.le hηhalf hηsize (hs i i.property) (hp i)
  refine ⟨s, p, ?_, ?_, fun i => (hbounds i).1, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, he⟩ := hnet z hz
    let i : s := ⟨a, ha⟩
    refine ⟨i, ?_⟩
    have ht := norm_sub_le_norm_sub_add_norm_sub z a (map (P (p i)) 0)
    have hc := hcent i
    rw [norm_sub_rev (a := map (P (p i)) 0)] at hc
    change ‖a - map (P (p i)) 0‖ ≤ R / 64 at hc
    linarith
  · intro i z hz
    have ht := norm_sub_le_norm_sub_add_norm_sub z (map (P (p i)) 0) (i : E)
    have hideal : ‖z - (i : E)‖ ≤ R / 8 := by linarith [hcent i]
    obtain ⟨y, hy, he⟩ := PerturbedAtlas.local_preimage (i : E)
      (error (i : E) (P (p i)).1 (P (p i)).2.1 (P (p i)).2.2.1 (P (p i)).2.2.2)
      R hR.le (hbounds i).2.1 (hbounds i).2.2 hideal
    refine ⟨y, by linarith, ?_⟩
    simpa only [map, action_eq_affine (i : E)] using he
  · intro i z hz
    simpa only [map, action_eq_affine (i : E)] using
      PerturbedAtlas.forward_bound (i : E)
        (error (i : E) (P (p i)).1 (P (p i)).2.1 (P (p i)).2.2.1 (P (p i)).2.2.2)
        R hR.le (hs i i.property) (hbounds i).2.1 hz
  · intro i x hx y hy
    simpa only [map, action_eq_affine (i : E)] using
      PerturbedAtlas.forward_contracts (i : E)
        (error (i : E) (P (p i)).1 (P (p i)).2.1 (P (p i)).2.2.1 (P (p i)).2.2.2)
        R (hbounds i).2.2 hx hy

end AmplitudeNorm.FiniteContractingAtlas
