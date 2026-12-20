import AmplitudeNorm.PhysicalAtlasRealization

/-! Algebraic target chart conversion. This file treats targets whose selected
initial coordinate is nonzero; moving an arbitrary nonzero coordinate into the
initial slot is a separate coordinate-permutation step. -/
namespace AmplitudeNorm.CompilerTargetChart
open ProjectiveWords

 noncomputable def coordinates {n : ℕ} (ψ : Option (Fin n) → ℂ) : Fin n → ℂ :=
  fun i => ψ (some i) / ψ none

 theorem scaled_chart {n : ℕ} (ψ : Option (Fin n) → ℂ) (h : ψ none ≠ 0) :
    ψ none • chart (coordinates ψ) = ψ := by
  funext j
  cases j with
  | none => simp [chart]
  | some i => simp [chart, coordinates, mul_div_cancel₀ _ h]

 theorem coordinates_algebraic {n : ℕ} (ψ : Option (Fin n) → ℂ)
    (hψ : ∀ j, IsAlgebraic ℚ (ψ j)) : ∀ i, IsAlgebraic ℚ (coordinates ψ i) := by
  intro i
  simpa only [coordinates, div_eq_mul_inv] using (hψ (some i)).mul (hψ none).inv

 theorem scaled_chart_error {n : ℕ} (ψ : Option (Fin n) → ℂ)
    (h : ψ none ≠ 0) (z : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (ψ none • chart z) : EuclideanSpace ℂ (Option (Fin n))) -
      WithLp.toLp 2 ψ‖ = ‖ψ none‖ *
      ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℂ (Option (Fin n))) -
        WithLp.toLp 2 (chart (coordinates ψ))‖ := by
  conv_lhs => rw [← scaled_chart ψ h]
  simp only [Pi.smul_apply, chart, smul_eq_mul, mul_one]
  rw [WithLp.toLp_smul, WithLp.toLp_smul, ← smul_sub, norm_smul]

 theorem scaled_chart_error_unit {n : ℕ} (ψ : Option (Fin n) → ℂ)
    (h : ψ none ≠ 0) (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Option (Fin n)))‖ = 1)
    (z : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (ψ none • chart z) : EuclideanSpace ℂ (Option (Fin n))) -
      WithLp.toLp 2 ψ‖ ≤
      ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℂ (Option (Fin n))) -
        WithLp.toLp 2 (chart (coordinates ψ))‖ := by
  rw [scaled_chart_error ψ h]
  have hc : ‖ψ none‖ ≤ 1 := by
    simpa only [hu, WithLp.ofLp_toLp] using
      (PiLp.norm_apply_le (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Option (Fin n))) none)
  exact mul_le_of_le_one_left (norm_nonneg _) hc

 theorem rescale_output {k n : ℕ} (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (ψ : Option (Fin n) → ℂ) (hψ : ψ none ≠ 0) (z : Fin n → ℂ) (s : ℂ) :
    s • embed.mulVec (chart z) = (s / ψ none) • embed.mulVec (ψ none • chart z) := by
  rw [Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ hψ]

/-- The same genuine FP machine prepares any fixed finite algebraic unit family
lying in the selected computational chart. The nonzero-chart premise is explicit. -/
theorem unit_target_compiler {G : Library} {k n u : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (Matrix.GeneralLinearGroup (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val))
    (ψ : Fin u → Option (Fin n) → ℂ)
    (hψ : ∀ r j, IsAlgebraic ℚ (ψ r j))
    (hn : ∀ r, ψ r none ≠ 0)
    (hu : ∀ r, ‖(WithLp.toLp 2 (ψ r) : EuclideanSpace ℂ (Option (Fin n)))‖ = 1) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ letters : Fin t → Gadget G k k,
      ∃ f : Fin u → ℕ → List ℕ,
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r d, ∃ w : List (Fin t), ∃ lam : ℂ, ∃ v : Option (Fin n) → ℂ,
        f r d = w.map Fin.val ∧ w.length = d ∧ lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧
        (PhysicalCompilerWord.compile letters w).matrix.mulVec (embed.mulVec (Pi.single none 1)) =
          lam • embed.mulVec v ∧
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Option (Fin n))) -
          WithLp.toLp 2 (ψ r)‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d) := by
  obtain ⟨R, hR, t, letters, f, hfp, hout⟩ :=
    PhysicalAtlasRealization.physical_compiler embed S halg hdense hphysical
      (fun r => coordinates (ψ r)) (fun r => coordinates_algebraic (ψ r) (hψ r))
  refine ⟨R, hR, t, letters, f, hfp, ?_⟩
  intro r d
  obtain ⟨w, s, z, hf, hlen, hs, hsa, he, herr⟩ := hout r d
  refine ⟨w, s / ψ r none, ψ r none • chart z, hf, hlen,
    div_ne_zero hs (hn r), ?_, ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using hsa.mul (hψ r none).inv
  · exact he.trans (rescale_output embed (ψ r) (hn r) z s)
  · exact (scaled_chart_error_unit (ψ r) (hn r) (hu r) z).trans herr

end AmplitudeNorm.CompilerTargetChart
