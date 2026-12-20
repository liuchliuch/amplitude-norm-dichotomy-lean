import AmplitudeNorm.CoherentMeasurementRecoveryFinite
import AmplitudeNorm.CoherentControlClosure

/-! Concrete connection of polynomial selection to physical Gram inversion.
The minor polynomial is supplied with an equality to a literal row minor,
not with the desired full-rank selection as a premise. Constructing these
polynomials uniformly from arbitrary symbolic circuits is still separate. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A nonzero square row minor certifies the exact Gram condition consumed by
the reversible-branch API. -/
theorem gram_det_ne_zero_of_minor {m : Type*} [Fintype m]
    (A : Matrix m (Bits 1) ℂ) (rows : Bits 1 → m)
    (hminor : (A.submatrix rows id).det ≠ 0) :
    (A.conjTranspose * A).det ≠ 0 := by
  have hi : Function.Injective A.mulVec := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero hminor
    funext i
    exact congrFun hxy (rows i)
  exact (Matrix.PosDef.conjTranspose_mul_self A hi).det_pos.ne'

/-- Choose an actual orthogonal measurement with both children full rank,
while preserving a homogeneous witness. Only a nonzero literal minor
polynomial, not a chosen full-rank branch, is assumed. -/
theorem select_full_rank_measurement {G : Library} {n : ℕ}
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ)
    (S : Set (ℂ × ℂ)) (hS : S.Infinite)
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (ortho : (ℂ × ℂ) → (ℂ × ℂ)) (hinj : Function.Injective ortho)
    (hclosed : ∀ v ∈ S, ortho v ∈ S)
    (effect : (ℂ × ℂ) → UnaryEffect)
    (havailable : ∀ v ∈ S, effect v ∈ rectangularClosure G 1 0)
    (heffect : ∀ v ∈ S, effect v ≠ 0)
    (horthogonal : ∀ v ∈ S,
      ∑ x, effect v Fin.elim0 x * star (effect (ortho v) Fin.elim0 x) = 0)
    (rows : Bits 1 → Bits n) (d e : ℕ)
    (minor : Fin (d+1) → ℂ) (witness : Fin (e+1) → ℂ)
    (hm : minor ≠ 0) (hw : witness ≠ 0)
    (hminor : ∀ v ∈ S,
      ((measureMatrix T (effect v)).submatrix rows id).det = binaryEval d minor v) :
    ∃ v ∈ S,
      effect v ∈ rectangularClosure G 1 0 ∧
      effect (ortho v) ∈ rectangularClosure G 1 0 ∧
      effect v ≠ 0 ∧ effect (ortho v) ≠ 0 ∧
      (∑ x, effect v Fin.elim0 x * star (effect (ortho v) Fin.elim0 x) = 0) ∧
      ((measureMatrix T (effect v)).conjTranspose * measureMatrix T (effect v)).det ≠ 0 ∧
      ((measureMatrix T (effect (ortho v))).conjTranspose *
        measureMatrix T (effect (ortho v))).det ≠ 0 ∧
      binaryEval e witness v ≠ 0 := by
  obtain ⟨v, hv, hov, ⟨_, hm0⟩, ⟨_, hm1⟩, ⟨_, hw0⟩⟩ :=
    exists_pair_preserving_residuals S hS hnz hdist ortho hinj hclosed d e
      (fun _ : Unit => minor) (fun _ : Unit => witness) ⟨(), hm⟩ ⟨(), hw⟩
  refine ⟨v, hv, havailable v hv, havailable _ hov, heffect v hv,
    heffect _ hov, horthogonal v hv, ?_, ?_, hw0⟩
  · exact gram_det_ne_zero_of_minor _ rows (by rwa [hminor v hv])
  · exact gram_det_ne_zero_of_minor _ rows (by rwa [hminor _ hov])

/-- The one-step branch constructor matches the existing recursive predicate.
It is useful after `select_full_rank_measurement`, with no extra rank premise. -/
theorem fullRankClosedBranch_one {G : Library}
    (T : Matrix (Bits 2) (Bits 1) ℂ) (e f : UnaryEffect)
    (he : e ∈ rectangularClosure G 1 0) (hf : f ∈ rectangularClosure G 1 0)
    (he0 : e ≠ 0) (hf0 : f ≠ 0)
    (ho : ∑ x, e Fin.elim0 x * star (f Fin.elim0 x) = 0)
    (hed : ((measureMatrix T e).conjTranspose * measureMatrix T e).det ≠ 0)
    (hfd : ((measureMatrix T f).conjTranspose * measureMatrix T f).det ≠ 0) :
    FullRankClosedBranch G 1 T (fun _ => e) (fun _ => f) :=
  ⟨he, hf, he0, hf0, ho, hed, hfd, hed⟩

/-- Generic two-output isometries yield a reversible unary contraction while
preserving the requested test form, without a FullRankClosedBranch premise. -/
theorem exists_reversible_one_measurement {G : Library}
    (T : Matrix (Bits 2) (Bits 1) ℂ)
    (S : Set (ℂ × ℂ)) (hS : S.Infinite)
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (ortho : (ℂ × ℂ) → (ℂ × ℂ)) (hinj : Function.Injective ortho)
    (hclosed : ∀ v ∈ S, ortho v ∈ S)
    (effect : (ℂ × ℂ) → UnaryEffect)
    (havailable : ∀ v ∈ S, effect v ∈ rectangularClosure G 1 0)
    (heffect : ∀ v ∈ S, effect v ≠ 0)
    (horthogonal : ∀ v ∈ S,
      ∑ x, effect v Fin.elim0 x * star (effect (ortho v) Fin.elim0 x) = 0)
    (rows : Bits 1 → Bits 1) (d e : ℕ)
    (minor : Fin (d+1) → ℂ) (witness : Fin (e+1) → ℂ)
    (hm : minor ≠ 0) (hw : witness ≠ 0)
    (hminor : ∀ v ∈ S,
      ((measureMatrix T (effect v)).submatrix rows id).det = binaryEval d minor v)
    (hT : T ∈ rectangularClosure G 1 2)
    (r : ℝ) (hr : 0 < r) (hiso : T.conjTranspose * T = (r : ℂ) • 1) :
    ∃ v ∈ S, binaryEval e witness v ≠ 0 ∧
      measureMatrix T (effect v) ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (measureMatrix T (effect v))⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨v, hv, he, hf, he0, hf0, ho, hed, hfd, hwv⟩ :=
    select_full_rank_measurement T S hS hnz hdist ortho hinj hclosed effect
      havailable heffect horthogonal rows d e minor witness hm hw hminor
  have hb := fullRankClosedBranch_one T _ _ he hf he0 hf0 ho hed hfd
  exact ⟨v, hv, hwv, full_rank_closed_orthogonal_branch_reversible 1 T
    (fun _ => effect v) (fun _ => effect (ortho v)) hT r hr hiso hb⟩

end AmplitudeNorm.CoherentMeasurementRecovery
