import AmplitudeNorm.DeterminantNormalization
import AmplitudeNorm.SixOddMatrixUnits

namespace AmplitudeNorm.PhysicalSectorInversion
open Matrix PhysicalRestrictionClosure SelectedSectorWords FramedSectorControl
open scoped Matrix.Norms.L2Operator

/-- Scalar saturation changes only the external projective factor. -/
theorem restriction_smul {G : Library} {n : ℕ} (s : Finset (Bits n))
    (c : ℂ) (hc : c ≠ 0) {M : Matrix {i // i ∈ s} {i // i ∈ s} ℂ}
    (hM : M ∈ restrictionClosure G s) : c • M ∈ restrictionClosure G s := by
  have h := image_closure_subset_closure_image (continuous_const_smul c)
    (Set.mem_image_of_mem (fun A => c • A) hM)
  apply (closure_mono ?_) h
  rintro N ⟨M,⟨T,hT,z,hz,rfl⟩,rfl⟩
  exact ⟨T,hT,c*z,mul_ne_zero hc hz,smul_smul c z _⟩

section Conjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def conjugateHom (u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ →* Matrix ι ι ℂ where
  toFun M := (u : Matrix ι ι ℂ)*M*(↑u⁻¹ : Matrix ι ι ℂ)
  map_one' := by simp
  map_mul' M N := by simp [mul_assoc]

noncomputable def conjugateClosure (S : Submonoid (Matrix ι ι ℂ))
    (u : (Matrix ι ι ℂ)ˣ) : Submonoid (Matrix ι ι ℂ) := S.comap (conjugateHom u)

theorem conjugateClosure_closed (S : Submonoid (Matrix ι ι ℂ))
    (hS : IsClosed (S : Set (Matrix ι ι ℂ))) (u : (Matrix ι ι ℂ)ˣ) :
    IsClosed (conjugateClosure S u : Set (Matrix ι ι ℂ)) := by
  apply hS.preimage
  change Continuous (fun M : Matrix ι ι ℂ => (u : Matrix ι ι ℂ)*M*(↑u⁻¹ : Matrix ι ι ℂ))
  fun_prop

theorem conjugateClosure_smul (S : Submonoid (Matrix ι ι ℂ))
    (hs : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S) (u : (Matrix ι ι ℂ)ˣ)
    (c : ℂ) (hc : c ≠ 0) {M : Matrix ι ι ℂ} (hM : M ∈ conjugateClosure S u) :
    c • M ∈ conjugateClosure S u := by
  change (u : Matrix ι ι ℂ)*(c • M)*(↑u⁻¹ : Matrix ι ι ℂ) ∈ S
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact hs c hc _ hM

@[simp] theorem reversible_conjugate (S : Submonoid (Matrix ι ι ℂ))
    (u : (Matrix ι ι ℂ)ˣ) (w : (Matrix ι ι ℂ)ˣ) :
    w ∈ reversibleCore (conjugateClosure S u) ↔ w ∈ conjugateGroup (reversibleCore S) u := by
  change ((u : Matrix ι ι ℂ)*w*(↑u⁻¹ : Matrix ι ι ℂ) ∈ S ∧
    (u : Matrix ι ι ℂ)*(↑w⁻¹ : Matrix ι ι ℂ)*(↑u⁻¹ : Matrix ι ι ℂ) ∈ S) ↔
    ((↑(u*w*u⁻¹) : Matrix ι ι ℂ) ∈ S ∧ (↑((u*w*u⁻¹)⁻¹) : Matrix ι ι ℂ) ∈ S)
  simp only [_root_.mul_inv_rev,inv_inv,Units.val_mul,mul_assoc]

/-- Inside the unit ball invertibility itself follows from the Neumann series;
users of the physical interface need not supply a GL witness. -/
theorem matrix_near_group [Nonempty ι]
    (S : Submonoid (Matrix ι ι ℂ)) (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (ε : ℝ) (hε : 0 < ε)
    (hlocal : ∀ w : (Matrix ι ι ℂ)ˣ, (w : Matrix ι ι ℂ) ∈ S →
      ‖(w : Matrix ι ι ℂ)-1‖ < ε → w ∈ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix ι ι ℂ, M ∈ S → ‖M-1‖ < δ →
      ∃ w : (Matrix ι ι ℂ)ˣ, (w : Matrix ι ι ℂ) = M ∧ w ∈ H := by
  refine ⟨min ε 1,lt_min hε (by norm_num),?_⟩
  intro M hM hn
  have hnorm : ‖1-M‖ < 1 := by rw [norm_sub_rev]; exact hn.trans_le (min_le_right _ _)
  have hunit : IsUnit M := by
    simpa using (isUnit_one_sub_of_norm_lt_one hnorm)
  obtain ⟨w,hw⟩ := hunit
  exact ⟨w,hw,hlocal w (hw.symm ▸ hM) (by rw [hw]; exact hn.trans_le (min_le_left _ _))⟩

end Conjugate

/-- Every sufficiently small actual weight-sector word is in the genuine
reversible group, not merely in the forward semigroup. -/
theorem sixWeight_near_mem_group {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (hW : AllSelectedWeight G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : (Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ)ˣ,
      (w : Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ) ∈ restrictionClosure G sixWeight →
      ‖(w : Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ)-1‖ < ε → w ∈ sectorGroup G sixWeight := by
  have hSL := RealComplexControlIntegration.sixWeight_real_SL hG hf hW
  obtain ⟨ε,hε,hinv⟩ := DeterminantNormalization.inverse_near_one_of_card
    (ι := SixWeightConnectivity.Vertex) (by decide)
    (restrictionClosure G sixWeight) isClosed_closure
    (fun c hc M hM => restriction_smul sixWeight c hc hM)
    (fun g => (hSL (by exact ⟨g,rfl⟩)).1)
  exact ⟨ε,hε,fun w hw hn => ⟨hw,hinv w hw hn⟩⟩

/-- The odd-sector branch has the same genuine local inversion in its one
algebraic diagonal frame. Membership still means forward physical approximants. -/
theorem sixOdd_near_mem_group {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (hW : ¬ AllSelectedWeight G) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧ D.entry false = 1 ∧
      ∃ ε : ℝ, 0 < ε ∧
      ∀ w : (Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ)ˣ,
        (w : Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ) ∈
          conjugateClosure (restrictionClosure G sixOdd) (sectorFrameUnit D sixOdd) →
        ‖(w : Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ)-1‖ < ε →
        w ∈ framedSectorGroup D G sixOdd := by
  obtain ⟨D,hDa,hD0,hSL⟩ := SixOddMatrixUnits.sixOdd_real_SL hG hf hW
  let S := conjugateClosure (restrictionClosure G sixOdd) (sectorFrameUnit D sixOdd)
  have hS : IsClosed (S : Set (Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ)) :=
    conjugateClosure_closed _ isClosed_closure _
  have hs : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S := by
    intro c hc M hM
    exact conjugateClosure_smul _ (fun z hz N hN => restriction_smul sixOdd z hz hN) _ c hc hM
  have hreal (g : SpecialLinearGroup SixOddConnectivity.Vertex ℝ) :
      (RealComplexControlIntegration.realSLtoComplexGL g :
        Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ) ∈ S := by
    have hg := hSL (by exact ⟨g,rfl⟩)
    exact ((reversible_conjugate _ _ _).2 hg).1
  obtain ⟨ε,hε,hinv⟩ := DeterminantNormalization.inverse_near_one_of_card
    (ι := SixOddConnectivity.Vertex) (by decide) S hS hs hreal
  refine ⟨D,hDa,hD0,ε,hε,?_⟩
  intro w hw hn
  exact (reversible_conjugate _ _ _).1 ⟨hw,hinv w hw hn⟩

theorem sixWeight_near_matrix {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (hW : AllSelectedWeight G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ,
      M ∈ restrictionClosure G sixWeight → ‖M-1‖ < ε →
      ∃ w : (Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ)ˣ,
        (w : Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ) = M ∧
        w ∈ sectorGroup G sixWeight := by
  obtain ⟨ε,hε,hlocal⟩ := sixWeight_near_mem_group hG hf hW
  exact matrix_near_group _ _ ε hε hlocal

theorem sixOdd_near_matrix {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (hW : ¬ AllSelectedWeight G) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧ D.entry false = 1 ∧
      ∃ ε : ℝ, 0 < ε ∧
      ∀ M : Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ,
        M ∈ conjugateClosure (restrictionClosure G sixOdd) (sectorFrameUnit D sixOdd) →
        ‖M-1‖ < ε →
        ∃ w : (Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ)ˣ,
          (w : Matrix SixOddConnectivity.Vertex SixOddConnectivity.Vertex ℂ) = M ∧
          w ∈ framedSectorGroup D G sixOdd := by
  obtain ⟨D,hDa,hD0,ε,hε,hlocal⟩ := sixOdd_near_mem_group hG hf hW
  exact ⟨D,hDa,hD0,matrix_near_group _ _ ε hε hlocal⟩

end AmplitudeNorm.PhysicalSectorInversion
