import AmplitudeNorm.RealArbitraryTargetCompiler
import AmplitudeNorm.CompiledResource

/-! Real framed local resources, with actual complex physical extraction and
no assumption of complex projective density. -/
noncomputable section
namespace AmplitudeNorm.RealCompiledResource
open scoped MatrixGroups
open PhysicalCompilerWord CompilerResourceExtraction PhysicalExtraction RealProjectiveWords
 theorem local_resource {G : Library} {k n a b : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (hnorm : ∀ v : EuclideanSpace ℂ (Option (Fin n)), ‖Matrix.toEuclideanLin embed v‖ = ‖v‖)
    (hinit : ∀ j, ∃ x : Bits k, ∃ phase : ℂ, phase ≠ 0 ∧ IsAlgebraic ℚ phase ∧
      embed.mulVec (Pi.single j 1) = phase • Pi.single x 1)
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val.map Complex.ofReal))
    (ψ : Option (Fin n) → ℝ) (hψ : ∀ j, IsAlgebraic ℚ (ψ j))
    (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℝ (Option (Fin n)))‖ = 1)
    (D : Gadget G (k+a) b) (κ : ℂ) (hκ : κ ≠ 0) (hκalg : IsAlgebraic ℚ κ)
    (M : EuclideanSpace ℂ (Bits a) →L[ℂ] EuclideanSpace ℂ (Bits b))
    (hcertificate : gadgetOperator D (WithLp.toLp 2 (embed.mulVec (liftVec ψ))) = κ • M) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ letters : Fin t → Gadget G k k,
    ∃ x : Bits k, ∃ f : ℕ → List ℕ,
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list f ∧
      (∀ d, ∃ w : List (Fin t), ∃ lam : ℂ,
        f d = w.map Fin.val ∧ w.length = d ∧ lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧
        ‖lam⁻¹ • attachedOperator ((compile letters w).pinInput x) D - M‖ ≤
          ‖κ‖⁻¹ * ((R : ℝ) * (1 / 3 : ℝ)^d)) := by
  obtain ⟨j, R, hR, t, letters, f, hfp, hout⟩ :=
    RealArbitraryTargetCompiler.unit_target embed S halg hdense hphysical ψ hψ hu
  obtain ⟨x, phase, hp, hpa, hi⟩ := hinit j
  refine ⟨R, hR, t, letters, x, f, hfp, ?_⟩
  intro d
  obtain ⟨w, s, v, hf, hlen, hs, hsa, ho, herr⟩ := hout d
  have hprep := CompiledResource.prepare_column (compile letters w) embed j x phase s hp (liftVec v) hi ho
  have herr' : ‖(WithLp.toLp 2 (embed.mulVec (liftVec v)) : EuclideanSpace ℂ (Bits k)) -
      WithLp.toLp 2 (embed.mulVec (liftVec ψ))‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d := by
    have hn := hnorm (WithLp.toLp 2 (liftVec v - liftVec ψ))
    change ‖(WithLp.toLp 2 (embed.mulVec (liftVec v-liftVec ψ)) : EuclideanSpace ℂ (Bits k))‖ = _ at hn
    simp only [Matrix.mulVec_sub, WithLp.toLp_sub] at hn
    exact hn.le.trans ((lift_sub_norm v ψ).le.trans herr)
  refine ⟨w, s / phase * κ, hf, hlen, mul_ne_zero (div_ne_zero hs hp) hκ, ?_, ?_⟩
  · exact (by simpa only [div_eq_mul_inv] using (hsa.mul hpa.inv).mul hκalg)
  · exact (attached_normalized_error ((compile letters w).pinInput x) D _ _
      (s / phase) κ (div_ne_zero hs hp) hκ hprep M hcertificate).trans
      (mul_le_mul_of_nonneg_left herr' (inv_nonneg.mpr (norm_nonneg κ)))

end AmplitudeNorm.RealCompiledResource
