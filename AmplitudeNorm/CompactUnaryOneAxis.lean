import AmplitudeNorm.CompactUnaryBlochAction

/-! The actual available ray set has one supporting Bloch axis. Both the
four-ray case and the at-least-five-ray GHZ case are discharged explicitly. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace AmplitudeNorm.CompactUnary
open Matrix CompactGHZ

def HasFiveActualRays (G : Library) : Prop :=
  ∃ F : Fin 5 → Gadget G 0 1,
    (∀ i, ProjectiveGrid.NonzeroRay (rayCoordinates (F i))) ∧
    Pairwise (fun i j => ProjectiveGrid.DistinctRays (rayCoordinates (F i)) (rayCoordinates (F j)))

/-- An additional ray outside a four-ray family literally gives five actual rays. -/
theorem five_actual_of_fifth {G : Library} (F : Fin 4 → Gadget G 0 1)
    (hn : ∀ i, ProjectiveGrid.NonzeroRay (rayCoordinates (F i)))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (rayCoordinates (F i)) (rayCoordinates (F j))))
    (R : Gadget G 0 1) (hR : ProjectiveGrid.NonzeroRay (rayCoordinates R))
    (hnew : ∀ i, ProjectiveGrid.DistinctRays (rayCoordinates (F i)) (rayCoordinates R)) :
    HasFiveActualRays G := by
  let H : Fin 5 → Gadget G 0 1 := ![F 0,F 1,F 2,F 3,R]
  refine ⟨H,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hn _ | exact hR
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
    all_goals first
      | exact hd (by decide)
      | exact hnew _
      | exact Ne.symm (hnew _)

/-- If five actual rays do not exist, any fixed four-ray family covers all
actual nonzero Bloch vectors. -/
theorem no_five_actual_bloch_cover {G : Library} (hfive : ¬ HasFiveActualRays G)
    (F : Fin 4 → Gadget G 0 1)
    (hn : ∀ i, ProjectiveGrid.NonzeroRay (rayCoordinates (F i)))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (rayCoordinates (F i)) (rayCoordinates (F j))))
    (R : Gadget G 0 1) (hR : R.matrix ≠ 0) :
    ∃ i : Fin 4, bloch (rayCoordinates R) = bloch (rayCoordinates (F i)) := by
  have hr := (state_ne_zero_iff R).mp hR
  have hex : ∃ i, ¬ ProjectiveGrid.DistinctRays (rayCoordinates (F i)) (rayCoordinates R) := by
    by_contra! h
    exact hfive (five_actual_of_fifth F hn hd R hr h)
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  apply (bloch_eq_of_same_ray _ _ (hn i) hr ?_).symm
  exact not_not.mp hi

theorem bloch_computational_false (G : Library) :
    bloch (rayCoordinates (LiveWireNetwork.prepare G (fun _ : Fin 1 => false))) = blochZ := by
  have he : rayCoordinates (LiveWireNetwork.prepare G (fun _ : Fin 1 => false)) = (1,0) := by
    simp [rayCoordinates,LiveWireNetwork.prepare_matrix,
      show (fun _ : Fin 1 => false) ≠ (fun _ => true) from by decide,
      show (fun _ : Fin 1 => true) ≠ (fun _ => false) from by decide]
  rw [he]
  exact bloch_second_zero 1 one_ne_zero

theorem bloch_computational_true (G : Library) :
    bloch (rayCoordinates (LiveWireNetwork.prepare G (fun _ : Fin 1 => true))) = -blochZ := by
  have he : rayCoordinates (LiveWireNetwork.prepare G (fun _ : Fin 1 => true)) = (0,1) := by
    simp [rayCoordinates,LiveWireNetwork.prepare_matrix,
      show (fun _ : Fin 1 => false) ≠ (fun _ => true) from by decide,
      show (fun _ : Fin 1 => true) ≠ (fun _ => false) from by decide]
  rw [he]
  exact bloch_first_zero 1 one_ne_zero

/-- The four-ray branch produces a genuine supporting equator from the
computational pair and an actual coherent orthogonal pair. -/
theorem exists_axis_of_no_five {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (hfive : ¬ HasFiveActualRays (DaggerLibrary.library G)) :
    ∃ n : BlochVector, UnitBloch n ∧
      ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
        InAxisEquator n (bloch (rayCoordinates R)) := by
  obtain ⟨S,h₀,h₁⟩ := hcoh
  obtain ⟨Q,hq₀,hq₁,hsq,horth⟩ := exists_coherent_orthogonal_state hG S h₀ h₁
  let F : Fin 4 → Gadget (DaggerLibrary.library G) 0 1 :=
    ![LiveWireNetwork.prepare _ (fun _ => false),LiveWireNetwork.prepare _ (fun _ => true),S,Q]
  have hn : ∀ i, ProjectiveGrid.NonzeroRay (rayCoordinates (F i)) := by
    intro i
    fin_cases i
    · simp [F,rayCoordinates,ProjectiveGrid.NonzeroRay,LiveWireNetwork.prepare_matrix]
    · simp [F,rayCoordinates,ProjectiveGrid.NonzeroRay,LiveWireNetwork.prepare_matrix]
    · exact Or.inl h₀
    · exact Or.inl hq₀
  have hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (rayCoordinates (F i)) (rayCoordinates (F j))) := by
    intro i j hij
    have hb : (fun _ : Fin 1 => false) ≠ (fun _ => true) := by decide
    have hbt := Ne.symm hb
    change (rayCoordinates S).1 ≠ 0 at h₀
    change (rayCoordinates S).2 ≠ 0 at h₁
    unfold ProjectiveGrid.DistinctRays at hsq ⊢
    fin_cases i <;> fin_cases j <;>
      simp_all [F,rayCoordinates,LiveWireNetwork.prepare_matrix] <;>
      first | exact Ne.symm hsq | exact Ne.symm h₀ | exact Ne.symm h₁ | exact Ne.symm hq₀ | exact Ne.symm hq₁
  have hbs := bloch_unit (rayCoordinates S) (Or.inl h₀)
  have hbn : bloch (rayCoordinates S) ≠ blochZ := by
    have h := distinctRays_bloch_ne (rayCoordinates S) (1,0) (Or.inl h₀) (Or.inl one_ne_zero)
      (by simpa [ProjectiveGrid.DistinctRays,rayCoordinates] using (Ne.symm h₁))
    simpa only [bloch_second_zero 1 one_ne_zero] using h
  have hbnn : bloch (rayCoordinates S) ≠ -blochZ := by
    have h := distinctRays_bloch_ne (rayCoordinates S) (0,1) (Or.inl h₀) (Or.inr one_ne_zero)
      (by simpa [ProjectiveGrid.DistinctRays,rayCoordinates] using h₀)
    simpa only [bloch_first_zero 1 one_ne_zero] using h
  obtain ⟨n,hnormal,hzn,hsn⟩ := exists_unit_normal_to_two_axes blochZ_unit hbs hbn hbnn
  have hq : bloch (rayCoordinates Q) = -bloch (rayCoordinates S) := by
    apply orthogonal_bloch_antipodal _ _ (Or.inl h₀) (Or.inl hq₀)
    simpa only [unary_sum,rayCoordinates] using horth
  refine ⟨n,hnormal,?_⟩
  intro R hR
  refine ⟨bloch_unit _ ((state_ne_zero_iff R).mp hR),Or.inr (Or.inr ?_)⟩
  obtain ⟨i,hi⟩ := no_five_actual_bloch_cover hfive F hn hd R hR
  rw [hi]
  fin_cases i
  · simpa [F,bloch_computational_false] using hzn
  · simpa [F,bloch_computational_true,neg_dotProduct] using congrArg Neg.neg hzn
  · exact hsn
  · simpa [F,hq,neg_dotProduct] using congrArg Neg.neg hsn

/-- Convert the common unitary-frame Z-axis from the GHZ construction into
one literal axis in the original Bloch coordinates. -/
theorem axis_of_framed_axis {G : Library} (U : QubitMatrix) (hU : IsUnitary U)
    (h : ∀ R : Gadget G 0 1, R.matrix ≠ 0 → InAxisEquator blochZ (bloch (framedRay U R))) :
    ∃ n : BlochVector, UnitBloch n ∧
      ∀ R : Gadget G 0 1, R.matrix ≠ 0 → InAxisEquator n (bloch (rayCoordinates R)) := by
  let e : Fin 2 → ℂ := ![1,0]
  have he : e ≠ 0 := by intro hz; have := congrFun hz 0; norm_num [e] at this
  have hUd : IsUnitary U.conjTranspose := by simpa only [IsUnitary,Matrix.conjTranspose_conjTranspose] using And.symm hU
  let n := bloch (vectorRay (U.conjTranspose.mulVec e))
  refine ⟨n,bloch_unit _ ((vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero _ hUd e he)),?_⟩
  intro R hR
  have hv := (vectorRay_nonzero_iff (actualUnaryVector R)).mp ((state_ne_zero_iff R).mp hR)
  have ht := unitary_bloch_axisEquator U.conjTranspose hUd e
    (U.mulVec (actualUnaryVector R)) he (unitary_mulVec_nonzero U hU _ hv)
    (by simpa [vectorRay,e,framedRay,bloch_second_zero 1 one_ne_zero] using h R hR)
  have hcancel : U.conjTranspose.mulVec (U.mulVec (actualUnaryVector R)) = actualUnaryVector R := by
    rw [Matrix.mulVec_mulVec,hU.1,Matrix.one_mulVec]
  rw [hcancel] at ht
  exact ht

/-- One supporting axis exists under the original compact coherent
hypotheses, with no assumption that a fifth ray is available. -/
theorem exists_actual_one_axis {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ n : BlochVector, UnitBloch n ∧
      ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
        InAxisEquator n (bloch (rayCoordinates R)) := by
  by_cases hfive : HasFiveActualRays (DaggerLibrary.library G)
  · obtain ⟨F,hn,hd⟩ := hfive
    obtain ⟨U,hU,haxis⟩ := exists_one_axis_of_five_rays hG hcoh F hn hd g hg
    exact axis_of_framed_axis U hU haxis
  · exact exists_axis_of_no_five hG hcoh hfive

end AmplitudeNorm.CompactUnary
