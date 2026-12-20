import AmplitudeNorm.ProjectiveGrid

/-! Finite exceptional ray sets for generic measurements. The coefficient index
may encode all remaining boundary variables, including an unmeasured input.
No density or infinitude of physically available orthogonal rays is asserted. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open ProjectiveGrid

variable {K : Type*} [Field K]

/-- A nonzero binary form has finitely many zeros on distinct nonzero rays.
Representatives need not lie in the affine chart. -/
theorem finite_binary_zeros (S : Set (K × K))
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (d : ℕ) (c : Fin (d + 1) → K) (hc : c ≠ 0) :
    {v ∈ S | binaryEval d c v = 0}.Finite := by
  classical
  by_contra h
  have hi : {v ∈ S | binaryEval d c v = 0}.Infinite := h
  obtain ⟨T, hT, hf, hcard⟩ := hi.exists_subset_ncard_eq (d + 1)
  apply hc
  apply binary_coeff_zero_of_ray_grid d c hf.toFinset
  · intro v hv
    exact hnz v (hT (hf.mem_toFinset.mp hv)).1
  · intro v hv w hw hne
    exact hdist v (hT (hf.mem_toFinset.mp hv)).1 w
      (hT (hf.mem_toFinset.mp hw)).1 hne
  · rw [← Set.ncard_eq_toFinset_card T hf, hcard]
  · intro v hv
    exact (hT (hf.mem_toFinset.mp hv)).2

/-- Vanishing identically in the remaining variables is exceptional: choose
one nonzero coefficient rather than specialize the remaining variables. -/
theorem finite_residual_zeros {β : Type*} (S : Set (K × K))
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (d : ℕ) (c : β → Fin (d + 1) → K) (hc : ∃ b, c b ≠ 0) :
    {v ∈ S | ∀ b, binaryEval d (c b) v = 0}.Finite := by
  obtain ⟨b, hb⟩ := hc
  exact (finite_binary_zeros S hnz hdist d (c b) hb).subset
    (fun v hv => ⟨hv.1, hv.2 b⟩)

/-- Simultaneously avoid a finite bad set for the selected outcome and its
orthogonal partner, and an independent finite witness-destruction set. -/
theorem exists_pair_avoiding {α : Type*} (S : Set α) (hS : S.Infinite)
    (ortho : α → α) (hinj : Function.Injective ortho)
    (hclosed : ∀ x ∈ S, ortho x ∈ S)
    (B W : Set α) (hB : B.Finite) (hW : W.Finite) :
    ∃ x ∈ S, ortho x ∈ S ∧ x ∉ B ∧ ortho x ∉ B ∧ x ∉ W := by
  have hf : (B ∪ (ortho ⁻¹' B) ∪ W).Finite :=
    (hB.union (hB.preimage hinj.injOn)).union hW
  obtain ⟨x, hx⟩ := (hS.sdiff hf).nonempty
  refine ⟨x, hx.1, hclosed x hx.1, ?_, ?_, ?_⟩
  · exact fun h => hx.2 (Or.inl (Or.inl h))
  · exact fun h => hx.2 (Or.inl (Or.inr h))
  · exact fun h => hx.2 (Or.inr h)

/-- Generic measurement choice retains a residual minor on both outcomes and
an arbitrary residual witness on the chosen outcome. The coefficient types
are unrestricted: a free input remains symbolic, not sampled. -/
theorem exists_pair_preserving_residuals {β γ : Type*}
    (S : Set (K × K)) (hS : S.Infinite)
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (ortho : (K × K) → (K × K)) (hinj : Function.Injective ortho)
    (hclosed : ∀ v ∈ S, ortho v ∈ S)
    (d e : ℕ) (minor : β → Fin (d + 1) → K)
    (witness : γ → Fin (e + 1) → K)
    (hm : ∃ b, minor b ≠ 0) (hw : ∃ b, witness b ≠ 0) :
    ∃ v ∈ S, ortho v ∈ S ∧
      (∃ b, binaryEval d (minor b) v ≠ 0) ∧
      (∃ b, binaryEval d (minor b) (ortho v) ≠ 0) ∧
      (∃ b, binaryEval e (witness b) v ≠ 0) := by
  classical
  obtain ⟨v, hv, hov, hm0, hm1, hw0⟩ := exists_pair_avoiding S hS ortho hinj hclosed
    _ _ (finite_residual_zeros S hnz hdist d minor hm)
    (finite_residual_zeros S hnz hdist e witness hw)
  refine ⟨v, hv, hov, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hm0 ⟨hv, h⟩
  · by_contra h
    push Not at h
    exact hm1 ⟨hov, h⟩
  · by_contra h
    push Not at h
    exact hw0 ⟨hv, h⟩

/-- After fixed boundaries have been selected, finitely many nonzero residual
forms in the optional free input have one common finite exceptional set. -/
theorem finite_common_exceptional_set {ι : Type*} [Finite ι]
    (S : Set (K × K)) (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (d : ι → ℕ) (c : ∀ i, Fin (d i + 1) → K) (hc : ∀ i, c i ≠ 0) :
    ∃ F : Set (K × K), F.Finite ∧ F ⊆ S ∧
      ∀ v ∈ S \ F, ∀ i, binaryEval (d i) (c i) v ≠ 0 := by
  let F : Set (K × K) := ⋃ i, {v ∈ S | binaryEval (d i) (c i) v = 0}
  refine ⟨F, Set.finite_iUnion (fun i => finite_binary_zeros S hnz hdist _ _ (hc i)), ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact hi.1
  · intro v hv i he
    exact hv.2 (Set.mem_iUnion.mpr ⟨i, hv.1, he⟩)

end AmplitudeNorm.CoherentMeasurementRecovery
