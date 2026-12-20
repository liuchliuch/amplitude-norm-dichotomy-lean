import AmplitudeNorm.RealPhysicalScalarCompiler

namespace AmplitudeNorm.RealScalarTargetChart
open ProjectiveWords RealProjectiveWords
 noncomputable def coordinates {n : ℕ} (ψ : Option (Fin n) → ℝ) : Fin n → ℝ :=
  fun i => ψ (some i) / ψ none

 theorem scaled_chart {n : ℕ} (ψ : Option (Fin n) → ℝ) (h : ψ none ≠ 0) :
    ψ none • chart (coordinates ψ) = ψ := by
  funext j
  cases j with
  | none => simp [chart]
  | some i => simp [chart, coordinates, mul_div_cancel₀ _ h]

 theorem coordinates_algebraic {n : ℕ} (ψ : Option (Fin n) → ℝ)
    (hψ : ∀ j, IsAlgebraic ℚ (ψ j)) : ∀ i, IsAlgebraic ℚ (coordinates ψ i) := by
  intro i
  simpa only [coordinates, div_eq_mul_inv] using (hψ (some i)).mul (hψ none).inv

 theorem scaled_chart_error {n : ℕ} (ψ : Option (Fin n) → ℝ)
    (h : ψ none ≠ 0) (z : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (ψ none • chart z) : EuclideanSpace ℝ (Option (Fin n))) -
      WithLp.toLp 2 ψ‖ = ‖ψ none‖ *
      ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℝ (Option (Fin n))) -
        WithLp.toLp 2 (chart (coordinates ψ))‖ := by
  conv_lhs => rw [← scaled_chart ψ h]
  simp only [Pi.smul_apply, chart, smul_eq_mul, mul_one]
  rw [WithLp.toLp_smul, WithLp.toLp_smul, ← smul_sub, norm_smul]

 theorem scaled_chart_error_unit {n : ℕ} (ψ : Option (Fin n) → ℝ)
    (h : ψ none ≠ 0) (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℝ (Option (Fin n)))‖ = 1)
    (z : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (ψ none • chart z) : EuclideanSpace ℝ (Option (Fin n))) -
      WithLp.toLp 2 ψ‖ ≤
      ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℝ (Option (Fin n))) -
        WithLp.toLp 2 (chart (coordinates ψ))‖ := by
  rw [scaled_chart_error ψ h]
  have hc : ‖ψ none‖ ≤ 1 := by
    simpa only [hu, WithLp.ofLp_toLp] using
      (PiLp.norm_apply_le (WithLp.toLp 2 ψ : EuclideanSpace ℝ (Option (Fin n))) none)
  exact mul_le_of_le_one_left (norm_nonneg _) hc
theorem unit_target_compiler {G : Library} {k n u : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (Matrix.GeneralLinearGroup (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val.map Complex.ofReal))
    (ψ : Fin u → Option (Fin n) → ℝ)
    (hψ : ∀ r j, IsAlgebraic ℚ (ψ r j))
    (hn : ∀ r, ψ r none ≠ 0)
    (hu : ∀ r, ‖(WithLp.toLp 2 (ψ r) : EuclideanSpace ℝ (Option (Fin n)))‖ = 1)
    (scale : Fin u → ℂ) (hscale : ∀ r, IsAlgebraic ℚ (scale r)) (hscale_ne : ∀ r, scale r ≠ 0) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ letters : Fin t → Gadget G k k,
      ∃ f : Fin u → ℕ → List ℕ, ∃ approx : Fin u → List ℕ × ℕ → ℚ,
      ∃ F : AlgebraicDataField, ∃ eval : Fin u → List ℕ → F.fixedField,
      ∃ logBound : Fin u → ℝ, (∀ r, 0 ≤ logBound r) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r, PlanarHom.Complexity.FP
        (PlanarHom.Complexity.BitEncoding.nat.list.prod PlanarHom.Complexity.BitEncoding.unaryNat)
        PlanarHom.Complexity.BitEncoding.rat (approx r)) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.nat.list F.fieldEncoding (eval r)) ∧
      (∀ r d, ∃ w : List (Fin t), ∃ s : ℂ, ∃ v : Option (Fin n) → ℝ,
        f r d = w.map Fin.val ∧ w.length = d ∧ s ≠ 0 ∧ IsAlgebraic ℚ s ∧
        (PhysicalCompilerWord.compile letters w).matrix.mulVec (embed.mulVec (Pi.single none 1)) =
          s • embed.mulVec (liftVec v) ∧
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin n))) -
          WithLp.toLp 2 (ψ r)‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d ∧
        |Real.log ‖scale r * s‖| ≤ logBound r * (d+1) ∧
        ((eval r (f r d) : F.fixedField) : ℂ) = scale r * s ∧
        ∀ p, |(approx r (f r d,p) : ℝ) - ‖scale r * s‖| ≤ ‖scale r * s‖ / (2 : ℝ)^p) := by
  have hsc : ∀ r, IsAlgebraic ℚ (scale r / (ψ r none : ℂ)) := by
    intro r
    have ha : IsAlgebraic ℚ (ψ r none : ℂ) := (hψ r none).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    rw [div_eq_mul_inv]
    exact (hscale r).mul ha.inv
  obtain ⟨R, hR, t, letters, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, hout⟩ :=
    RealPhysicalScalarCompiler.physical_scalar_compiler embed S halg hdense hphysical
      (fun r => coordinates (ψ r)) (fun r => coordinates_algebraic (ψ r) (hψ r))
      (fun r => scale r / (ψ r none : ℂ)) hsc
      (fun r => div_ne_zero (hscale_ne r) (by exact_mod_cast hn r))
  refine ⟨R, hR, t, letters, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, ?_⟩
  intro r d
  obtain ⟨w, s, z, hf, hlen, hs, hsa, he, herr, hlog, heval, haerr⟩ := hout r d
  have hc : (ψ r none : ℂ) ≠ 0 := by exact_mod_cast hn r
  refine ⟨w, s / (ψ r none : ℂ), ψ r none • chart z, hf, hlen,
    div_ne_zero hs hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ha : IsAlgebraic ℚ (ψ r none : ℂ) :=
      (hψ r none).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    rw [div_eq_mul_inv]
    exact hsa.mul ha.inv
  · have hl : liftVec (ψ r none • chart z) = (ψ r none : ℂ) • liftVec (chart z) := by
      funext j
      simp [liftVec]
    rw [hl, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ hc]
    exact he
  · exact (scaled_chart_error_unit (ψ r) (hn r) (hu r) z).trans herr
  · have hh : scale r / (ψ r none : ℂ) * s = scale r * (s / (ψ r none : ℂ)) := by ring
    simpa only [hh] using hlog
  · have hh : scale r / (ψ r none : ℂ) * s = scale r * (s / (ψ r none : ℂ)) := by ring
    simpa only [hh] using heval
  · intro p
    have hh : scale r / (ψ r none : ℂ) * s = scale r * (s / (ψ r none : ℂ)) := by ring
    simpa only [hh] using haerr p

end AmplitudeNorm.RealScalarTargetChart
