import AmplitudeNorm.RealCompilerTargetPivot
import AmplitudeNorm.RealScalarTargetChart
import AmplitudeNorm.ProjectiveConjugationDensity

/-! Removing the nonzero-first-coordinate restriction by a mathematical
computational-basis permutation. No permutation gate is assumed available. -/
noncomputable section
namespace AmplitudeNorm.RealScalarArbitraryTarget
open scoped MatrixGroups
open RealCompilerTargetPivot PhysicalCompilerWord RealProjectiveWords

 theorem unit_target {G : Library} {k n : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val.map Complex.ofReal))
    (ψ : Option (Fin n) → ℝ) (hψ : ∀ j, IsAlgebraic ℚ (ψ j))
    (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℝ (Option (Fin n)))‖ = 1)
    (scale : Option (Fin n) → ℂ) (hscale : ∀ j, IsAlgebraic ℚ (scale j)) (hscale_ne : ∀ j, scale j ≠ 0) :
    ∃ j : Option (Fin n), ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ,
    ∃ letters : Fin t → Gadget G k k, ∃ f : ℕ → List ℕ,
    ∃ approx : List ℕ × ℕ → ℚ, ∃ F : AlgebraicDataField, ∃ eval : List ℕ → F.fixedField, ∃ logBound : ℝ, 0 ≤ logBound ∧
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list f ∧
      PlanarHom.Complexity.FP
        (PlanarHom.Complexity.BitEncoding.nat.list.prod PlanarHom.Complexity.BitEncoding.unaryNat)
        PlanarHom.Complexity.BitEncoding.rat approx ∧
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.nat.list F.fieldEncoding eval ∧
      (∀ d, ∃ w : List (Fin t), ∃ s : ℂ, ∃ v : Option (Fin n) → ℝ,
        f d = w.map Fin.val ∧ w.length = d ∧ s ≠ 0 ∧ IsAlgebraic ℚ s ∧
        (compile letters w).matrix.mulVec (embed.mulVec (Pi.single j 1)) =
          s • embed.mulVec (liftVec v) ∧
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin n))) -
          WithLp.toLp 2 ψ‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d ∧
        |Real.log ‖scale j * s‖| ≤ logBound * (d+1) ∧
        ((eval (f d) : F.fixedField) : ℂ) = scale j * s ∧
        ∀ p, |(approx (f d,p) : ℝ) - ‖scale j * s‖| ≤ ‖scale j * s‖ / (2 : ℝ)^p) := by
  obtain ⟨j, hj⟩ := exists_target_pivot ψ hu
  let P := pivot j
  let PC := Matrix.GeneralLinearGroup.map Complex.ofRealHom P
  let S' := (fun A : GL (Option (Fin n)) ℝ => P⁻¹ * A * P) '' S
  have hA' : ∀ A ∈ S', ∀ r s, IsAlgebraic ℚ (A.val r s) := by
    rintro A ⟨B, hB, rfl⟩ r s
    rw [conjugate_entry]
    exact halg B hB _ _
  have hp' : ∀ B ∈ S', ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * (embed * PC.val) =
        ν • ((embed * PC.val) * B.val.map Complex.ofReal) := by
    rintro B ⟨A, hA, rfl⟩
    obtain ⟨T, ν, hn, ha, he⟩ := hphysical A hA
    refine ⟨T, ν, hn, ha, ?_⟩
    have hh := CompilerTargetPivot.conjugate_sector embed PC
      (Matrix.GeneralLinearGroup.map Complex.ofRealHom A) T ν he
    change T.matrix * (embed * PC.val) = ν • ((embed * PC.val) *
      (Matrix.GeneralLinearGroup.map Complex.ofRealHom (P⁻¹ * A * P)).val)
    rw [map_mul, map_mul, map_inv]
    exact hh
  have hden' := ProjectiveConjugationDensity.conjugated_density P S hdense
  obtain ⟨R, hR, t, letters, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, hout⟩ := RealScalarTargetChart.unit_target_compiler
    (embed * PC.val) S' hA' hden' hp'
    (fun _ : Fin 1 => P.val.mulVec ψ)
    (fun _ => pivot_algebraic j ψ hψ) (fun _ => hj)
    (fun _ => (pivot_norm j ψ).trans hu)
    (fun _ => scale j) (fun _ => hscale j) (fun _ => hscale_ne j)
  refine ⟨j, R, hR, t, letters, f 0, approx 0, F, eval 0, logBound 0, hlog0 0, hfp 0, haFP 0, heFP 0, ?_⟩
  intro d
  obtain ⟨w, s, v, hf, hlen, hs, ha, he, herr, hlog, heval, haerr⟩ := hout 0 d
  refine ⟨w, s, P.val.mulVec v, hf, hlen, hs, ha, ?_, ?_, hlog, heval, haerr⟩
  · have hp : PC.val.mulVec (Pi.single none 1) = Pi.single j 1 := by
      have hh := lift_mulVec P.val (Pi.single none 1)
      rw [pivot_basis] at hh
      have hsingle (q : Option (Fin n)) : liftVec (Pi.single q (1 : ℝ)) = Pi.single q (1 : ℂ) := by
        funext a
        simp only [liftVec, Pi.single_apply]
        split_ifs <;> norm_num
      rw [hsingle, hsingle] at hh
      exact hh
    rw [← Matrix.mulVec_mulVec, hp] at he
    rw [← Matrix.mulVec_mulVec] at he
    have hv := lift_mulVec P.val v
    change PC.val.mulVec (liftVec v) = liftVec (P.val.mulVec v) at hv
    rw [hv] at he
    exact he
  · exact (pivot_error j v ψ).le.trans herr

end AmplitudeNorm.RealScalarArbitraryTarget
