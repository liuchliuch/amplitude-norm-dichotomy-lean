import AmplitudeNorm.PhysicalPairingResource
import AmplitudeNorm.FixedField
import AmplitudeNorm.CliffordAlgebraic
import AmplitudeNorm.DiagonalFrame
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace AmplitudeNorm.PhysicalPairingFrame
open PhysicalPairingResource PhysicalFlowClosure PhysicalTensorFlows

noncomputable def phase (p : ℂ) : ℂ := p / (‖p‖ : ℂ)

theorem phase_norm {p : ℂ} (hp : p ≠ 0) : ‖phase p‖ = 1 := by
  simp [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg p),norm_ne_zero_iff.mpr hp]

theorem norm_algebraic {p : ℂ} (hp : IsAlgebraic ℚ p) : IsAlgebraic ℚ (‖p‖ : ℂ) := by
  have hs := hp.mul (hp.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)
  have he : p * starRingEnd ℂ p = (‖p‖ : ℂ)^2 := by simpa using Complex.mul_conj' p
  change IsAlgebraic ℚ (p * starRingEnd ℂ p) at hs
  rw [he] at hs
  exact hs.of_pow (by norm_num)

theorem phase_algebraic {p : ℂ} (hp : IsAlgebraic ℚ p) : IsAlgebraic ℚ (phase p) :=
  CliffordAlgebraic.algebraic_div hp (norm_algebraic hp)

theorem anti_normalize (p q : ℂ) :
    anti p q * PositiveFilterClosure.positiveDiagonal (‖q‖⁻¹) (‖p‖⁻¹) = anti (phase p) (phase q) := by
  ext y x
  simp only [Matrix.mul_diagonal,PositiveFilterClosure.positiveDiagonal,anti,phase]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hy,hx,div_eq_mul_inv]

/-- Equalizing magnitudes is a positive physical-closure filter, not an assumed unitary gate. -/
theorem normalized_flip_mem {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (F : Gadget G 1 1) {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hF : F.matrix=anti p q) :
    anti (phase p) (phase q) ∈ physicalClosure G 1 := by
  rw [← anti_normalize]
  apply (physicalClosure G 1).mul_mem
  · rw [← hF]; exact actual_mem_closure F
  · exact PhysicalOddExistence.all_positive_diagonals hG hf
      (inv_pos.mpr (norm_pos_iff.mpr hq)) (inv_pos.mpr (norm_pos_iff.mpr hp))

/-- Algebraic phases admit an algebraic common diagonal unitary balancing frame. -/
theorem balancing_frame {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hap : IsAlgebraic ℚ p) (haq : IsAlgebraic ℚ q) :
    ∃ D : DiagonalUnaryFrame, ∃ c : ℂ, c ≠ 0 ∧
      (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      D.entry false = 1 ∧ D.conjugate (anti (phase p) (phase q)) = c • anti 1 1 := by
  have hpn := phase_norm hp
  have hqn := phase_norm hq
  have hp0 : phase p ≠ 0 := norm_ne_zero_iff.mp (by rw [hpn]; norm_num)
  have hq0 : phase q ≠ 0 := norm_ne_zero_iff.mp (by rw [hqn]; norm_num)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (phase q / phase p) (by norm_num : 0 < 2)
  have hzn : ‖z‖=1 := by
    have hh := congrArg norm hz
    rw [norm_pow,norm_div,hpn,hqn] at hh
    have hn := norm_nonneg z
    norm_num at hh
    rcases hh with hh|hh
    · exact hh
    · linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; norm_num)
  have hza : IsAlgebraic ℚ z := by
    apply IsAlgebraic.of_pow (n := 2) (by norm_num)
    rw [hz]
    exact CliffordAlgebraic.algebraic_div (phase_algebraic haq) (phase_algebraic hap)
  let D : DiagonalUnaryFrame :=
    { entry := fun b => if b then z else 1
      unit_modulus := by intro b; cases b <;> simp [hzn] }
  have he : starRingEnd ℂ z * phase q = phase p * z := by
    rw [← Complex.inv_eq_conj hzn]
    have hh : phase q = z^2 * phase p := by rw [hz]; field_simp
    rw [hh]
    field_simp
  refine ⟨D,phase p*z,mul_ne_zero hp0 hz0,?_,rfl,?_⟩
  · intro b; cases b <;> simp only [D,if_false,if_true]
    · exact isAlgebraic_one
    · exact hza
  · ext y x
    simp only [DiagonalUnaryFrame.conjugate,DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_one]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp [D,anti,hy,hx,he]

/-- The actual pairing branch produces a physically available balanced flip and
an algebraic unitary frame; all remaining scalars are explicit and nonzero. -/
theorem exists_balanced_flip {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : ¬ SelectedSectorWords.AllSelectedWeight G) :
    ∃ p q : ℂ, ∃ D : DiagonalUnaryFrame, ∃ c : ℂ,
      ‖p‖=1 ∧ ‖q‖=1 ∧ c≠0 ∧ (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      D.entry false=1 ∧ anti p q ∈ physicalClosure G 1 ∧ D.conjugate (anti p q)=c • anti 1 1 := by
  obtain ⟨F,p,q,hp,hq,hF,hFsq⟩ := actual_antidiagonal hG hf hW
  have hap : IsAlgebraic ℚ p := by
    have hh := F.matrix_isAlgebraic (fun _ => false) (fun _ => true)
    simpa [hF,anti] using hh
  have haq : IsAlgebraic ℚ q := by
    have hh := F.matrix_isAlgebraic (fun _ => true) (fun _ => false)
    simpa [hF,anti] using hh
  obtain ⟨D,c,hc,hD,hD0,hconj⟩ := balancing_frame hp hq hap haq
  exact ⟨phase p,phase q,D,c,phase_norm hp,phase_norm hq,hc,hD,hD0,
    normalized_flip_mem hG hf F hp hq hF,hconj⟩

end AmplitudeNorm.PhysicalPairingFrame
