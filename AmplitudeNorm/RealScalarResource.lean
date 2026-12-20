import AmplitudeNorm.RealScalarArbitraryTarget
import AmplitudeNorm.CompiledResource

/-! Real framed local resources, with actual complex physical extraction and
no assumption of complex projective density. -/
noncomputable section
namespace AmplitudeNorm.RealScalarResource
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
    ∃ approx : List ℕ × ℕ → ℚ, ∃ F : AlgebraicDataField, ∃ eval : List ℕ → F.fixedField, ∃ logBound : ℝ, 0 ≤ logBound ∧
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list f ∧
      PlanarHom.Complexity.FP
        (PlanarHom.Complexity.BitEncoding.nat.list.prod PlanarHom.Complexity.BitEncoding.unaryNat)
        PlanarHom.Complexity.BitEncoding.rat approx ∧
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.nat.list F.fieldEncoding eval ∧
      (∀ d, ∃ w : List (Fin t), ∃ lam : ℂ,
        f d = w.map Fin.val ∧ w.length = d ∧ lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧
        ‖lam⁻¹ • attachedOperator ((compile letters w).pinInput x) D - M‖ ≤
          ‖κ‖⁻¹ * ((R : ℝ) * (1 / 3 : ℝ)^d) ∧
        |Real.log ‖lam‖| ≤ logBound * (d+1) ∧
        ((eval (f d) : F.fixedField) : ℂ) = lam ∧
        ∀ p, |(approx (f d,p) : ℝ) - ‖lam‖| ≤ ‖lam‖ / (2 : ℝ)^p) := by
  choose x phase hp hpa hi using hinit
  have hsc : ∀ j, IsAlgebraic ℚ (κ / phase j) := by
    intro j
    rw [div_eq_mul_inv]
    exact hκalg.mul (hpa j).inv
  obtain ⟨j, R, hR, t, letters, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, hout⟩ :=
    RealScalarArbitraryTarget.unit_target embed S halg hdense hphysical ψ hψ hu
      (fun j => κ / phase j) hsc (fun j => div_ne_zero hκ (hp j))
  refine ⟨R, hR, t, letters, x j, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, ?_⟩
  intro d
  obtain ⟨w, s, v, hf, hlen, hs, hsa, ho, herr, hlog, heval, haerr⟩ := hout d
  have hprep := CompiledResource.prepare_column (compile letters w) embed j (x j) (phase j) s (hp j) (liftVec v) (hi j) ho
  have herr' : ‖(WithLp.toLp 2 (embed.mulVec (liftVec v)) : EuclideanSpace ℂ (Bits k)) -
      WithLp.toLp 2 (embed.mulVec (liftVec ψ))‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d := by
    have hn := hnorm (WithLp.toLp 2 (liftVec v - liftVec ψ))
    change ‖(WithLp.toLp 2 (embed.mulVec (liftVec v-liftVec ψ)) : EuclideanSpace ℂ (Bits k))‖ = _ at hn
    simp only [Matrix.mulVec_sub, WithLp.toLp_sub] at hn
    exact hn.le.trans ((lift_sub_norm v ψ).le.trans herr)
  refine ⟨w, s / phase j * κ, hf, hlen, mul_ne_zero (div_ne_zero hs (hp j)) hκ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by simpa only [div_eq_mul_inv] using (hsa.mul (hpa j).inv).mul hκalg)
  · exact (attached_normalized_error ((compile letters w).pinInput (x j)) D _ _
      (s / phase j) κ (div_ne_zero hs (hp j)) hκ hprep M hcertificate).trans
      (mul_le_mul_of_nonneg_left herr' (inv_nonneg.mpr (norm_nonneg κ)))
  · have hh : κ / phase j * s = s / phase j * κ := by ring
    simpa only [hh] using hlog
  · have hh : κ / phase j * s = s / phase j * κ := by ring
    simpa only [hh] using heval
  · intro p
    have hh : κ / phase j * s = s / phase j * κ := by ring
    simpa only [hh] using haerr p

end AmplitudeNorm.RealScalarResource
