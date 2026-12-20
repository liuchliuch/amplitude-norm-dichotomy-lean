import AmplitudeNorm.CoherentControlFiniteOrthogonal

/-! Literal three-ray projective rigidity for unary matrices. This supplies
faithfulness of the finite orthogonal-ray action without importing a projective
classification theorem. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary

/-- A matrix fixing three distinct projective rays is scalar. The proof is
coefficient recovery for its binary quadratic fixed-point equation. -/
theorem matrix_scalar_of_three_fixed_rays (A : Matrix Bool Bool ℂ)
    (v : Fin 3 → ℂ × ℂ) (hn : ∀ i, ProjectiveGrid.NonzeroRay (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (v i) (v j)))
    (hfix : ∀ i,
      (A false false * (v i).1 + A false true * (v i).2) * (v i).2 =
      (v i).1 * (A true false * (v i).1 + A true true * (v i).2)) :
    ∃ c : ℂ, A = c • 1 := by
  classical
  let S : Finset (ℂ × ℂ) := Finset.univ.image v
  let c : Fin 3 → ℂ := ![-A true false, A false false - A true true, A false true]
  have hv : Function.Injective v := by
    intro i j he
    by_contra hij
    exact hd hij (by rw [he])
  have hcard : 2+1 ≤ S.card := by
    simp only [S, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hz : c = 0 := ProjectiveGrid.binary_coeff_zero_of_ray_grid 2 c S
    (by intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hn i)
    (by intro w hw z hz hwz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        exact hd (fun hij => hwz (congrArg v hij))) hcard
    (by intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        have h := hfix i
        simp only [ProjectiveGrid.binaryEval, Fin.sum_univ_succ]
        norm_num [c]
        linear_combination h)
  have h10 : A true false = 0 := by simpa [c] using congrFun hz 0
  have hdiag : A false false = A true true := by
    exact sub_eq_zero.mp (by simpa [c] using congrFun hz 1)
  have h01 : A false true = 0 := by simpa [c] using congrFun hz 2
  refine ⟨A false false, ?_⟩
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply, h10, h01, hdiag]

/-- Nonzero unary states have nonzero homogeneous coordinates. -/
theorem nonzero_coordinates (v : UnaryState) (hv : v ≠ 0) : ProjectiveGrid.NonzeroRay (coordinates v) := by
  by_contra hn
  change ¬ (_ ≠ 0 ∨ _ ≠ 0) at hn
  push Not at hn
  apply hv
  ext y z
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hz : z = Fin.elim0 := Subsingleton.elim _ _
  rw [hy, hz]
  cases y 0
  · exact hn.1
  · exact hn.2

/-- Matrix-indexed version of the three-ray scalar rigidity lemma. -/
theorem unary_scalar_of_three_fixed_rays (M : QMatrix 1) (v : Fin 3 → UnaryState)
    (hn : ∀ i, v i ≠ 0)
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (hfix : ∀ i, (coordinates (M*v i)).1 * (coordinates (v i)).2 =
      (coordinates (v i)).1 * (coordinates (M*v i)).2) : ∃ c : ℂ, M = c • 1 := by
  let A : Matrix Bool Bool ℂ := fun a b => M (fun _ => a) (fun _ => b)
  obtain ⟨c, hc⟩ := matrix_scalar_of_three_fixed_rays A (fun i => coordinates (v i))
    (fun i => nonzero_coordinates (v i) (hn i)) hd
    (by intro i; simpa only [coordinates, Matrix.mul_apply, unary_sum, A] using hfix i)
  refine ⟨c, ?_⟩
  ext y x
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
  rw [hy, hx]
  have he := congrArg (fun B : Matrix Bool Bool ℂ => B (y 0) (x 0)) hc
  have heq : ((fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => x 0)) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
  simpa only [A, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, heq] using he

/-- Two nonsingular unary maps with the same three projective images differ
by one nonzero scalar. This is the needed finite permutation faithfulness. -/
theorem unary_proportional_of_three_images (M N : QMatrix 1)
    (hM : M ≠ 0) (hN : IsUnit N) (v : Fin 3 → UnaryState)
    (hn : ∀ i, v i ≠ 0)
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (him : ∀ i, ProjectiveGrid.chart (coordinates (M*v i)) =
      ProjectiveGrid.chart (coordinates (N*v i))) :
    ∃ c : ℂ, c ≠ 0 ∧ M = c • N := by
  have hleft : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det N).mp hN)
  have hright : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det N).mp hN)
  have hfix (i : Fin 3) :
      (coordinates ((N⁻¹*M)*v i)).1 * (coordinates (v i)).2 =
      (coordinates (v i)).1 * (coordinates ((N⁻¹*M)*v i)).2 := by
    have he : (coordinates (M*v i)).1 * (coordinates (N*v i)).2 =
        (coordinates (N*v i)).1 * (coordinates (M*v i)).2 := by
      by_contra h
      exact ProjectiveGrid.chart_ne_of_distinct _ _ h (him i)
    have hw := coordinates_wedge_mul N⁻¹ (M*v i) (N*v i)
    rw [sub_eq_zero.mpr he, mul_zero] at hw
    simpa only [← Matrix.mul_assoc, hleft, Matrix.one_mul] using sub_eq_zero.mp hw
  obtain ⟨c, hc⟩ := unary_scalar_of_three_fixed_rays (N⁻¹*M) v hn hd hfix
  have he := congrArg (fun A : QMatrix 1 => N*A) hc
  have hm : M = c • N := by
    simpa only [← Matrix.mul_assoc, hright, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using he
  exact ⟨c, by intro hz; exact hM (by simpa [hz] using hm), hm⟩

/-- Reversibly available unary maps have only finitely many projective
classes if the orthogonally available rays are finite and contain a three-ray
frame. The representatives remain genuinely available and scalar-unitary. -/
theorem finite_reversible_projective_cover {G : Library}
    (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j)))) :
    ∃ L : Set (QMatrix 1), L.Finite ∧
      (∀ A ∈ L, IsUnit A ∧ A ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
        A⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧ IsScalarUnitary A) ∧
      (∀ M : QMatrix 1, IsUnit M → M ∈ PhysicalFlowClosure.physicalClosure G 1 →
        M⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 →
        ∃ A ∈ L, ∃ c : ℂ, c ≠ 0 ∧ M = c • A) := by
  classical
  let X := {M : QMatrix 1 // IsUnit M ∧ M ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    M⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1}
  let Q := {q : Option ℂ // q ∈ orthogonalRaySet G}
  letI : Finite Q := hf.to_subtype
  let f : X → Fin 3 → Q := fun M i =>
    ⟨ProjectiveGrid.chart (coordinates (M.val * v i)),
      ⟨M.val * v i, orthogonalState_mul M.val M.property.1 M.property.2.1 M.property.2.2
        (v i) (hv i), rfl⟩⟩
  let Y := Set.range f
  letI : Finite Y := (Set.toFinite Y).to_subtype
  let g : Y → X := fun y => Classical.choose y.property
  have hg (y : Y) : f (g y) = y.val := Classical.choose_spec y.property
  let L : Set (QMatrix 1) := Set.range (fun y : Y => (g y).val)
  refine ⟨L, Set.finite_range _, ?_, ?_⟩
  · rintro A ⟨y, rfl⟩
    have h := (g y).property
    exact ⟨h.1, h.2.1, h.2.2,
      reversible_scalarUnitary_of_finite_orthogonal_rays hf v hv hd _ h.1 h.2.1 h.2.2⟩
  · intro M hM hm hi
    let x : X := ⟨M, hM, hm, hi⟩
    let y : Y := ⟨f x, Set.mem_range_self x⟩
    refine ⟨(g y).val, Set.mem_range_self y, ?_⟩
    apply unary_proportional_of_three_images M (g y).val hM.ne_zero (g y).property.1
      v (fun i => (hv i).2.1) hd
    intro i
    have he := congrArg (fun z : Fin 3 → Q => (z i).val) (hg y)
    exact he.symm

end AmplitudeNorm.CoherentControl
