import AmplitudeNorm.CoherentRealFrameRecoveryRigidity

/-! Algebraic semantic diagonal coordinates selected by an actual coherent
preparation. This does not claim that the frame can be applied physically. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open PhysicalPairingFrame

/-- Dividing an algebraic nonzero coordinate by its modulus selects its phase. -/
theorem phase_realifies {z : ℂ} (hz : z ≠ 0) :
    star (phase z) * z = (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have he : star (phase z) = (phase z)⁻¹ := by
    simpa only [Complex.star_def] using (Complex.inv_eq_conj (phase_norm hz)).symm
  rw [he, phase]
  field_simp

/-- Both diagonal phases are algebraic and simultaneously realify the given
full-support unary vector. A global phase of the frame has no physical meaning. -/
theorem algebraic_diagonal_frame (v : Bool → ℂ) (hn : ∀ b, v b ≠ 0)
    (ha : ∀ b, IsAlgebraic ℚ (v b)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ b, star (D.entry b) * v b = (‖v b‖ : ℂ) := by
  refine ⟨⟨fun b => phase (v b), fun b => phase_norm (hn b)⟩,
    fun b => phase_algebraic (ha b), fun b => phase_realifies (hn b)⟩

/-- The actual preparation supplies algebraicity; no algebraicity of an
arbitrary closure representative is inferred. -/
theorem actual_preparation_algebraic_frame {G : Library} (T : Gadget G 0 1)
    (hn : ∀ b : Bool, T.matrix (fun _ => b) Fin.elim0 ≠ 0) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ b : Bool, star (D.entry b) * T.matrix (fun _ => b) Fin.elim0 =
        (‖T.matrix (fun _ => b) Fin.elim0‖ : ℂ) :=
  algebraic_diagonal_frame _ hn (fun _b => T.matrix_isAlgebraic _ _)

/-- Forward coherence itself provides the actual algebraic anchor for choosing
a diagonal frame. Identifying its real circle still requires the group argument. -/
theorem coherent_actual_algebraic_frame {G : Library} (h : G.HasForwardCoherence) :
    ∃ T : Gadget G 0 1, ∃ D : DiagonalUnaryFrame,
      (∀ b, T.matrix (fun _ => b) Fin.elim0 ≠ 0) ∧
      (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ b, star (D.entry b) * T.matrix (fun _ => b) Fin.elim0 =
        (‖T.matrix (fun _ => b) Fin.elim0‖ : ℂ) := by
  obtain ⟨T,h0,h1⟩ := h
  have hn : ∀ b : Bool, T.matrix (fun _ => b) Fin.elim0 ≠ 0 := by
    intro b; cases b
    · exact h0
    · exact h1
  obtain ⟨D,ha,hr⟩ := actual_preparation_algebraic_frame T hn
  exact ⟨T,D,hn,ha,hr⟩

end AmplitudeNorm.CoherentRealFrameRecovery
