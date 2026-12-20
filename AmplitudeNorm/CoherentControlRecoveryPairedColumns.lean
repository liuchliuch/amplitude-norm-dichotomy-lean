import AmplitudeNorm.CoherentControlRecoverySectorRays
import AmplitudeNorm.CoherentSpectrumRecoveryProjectors

/-! Opposite unary rays come from two actual computational columns of the
same circuit and the same constructed sector. No input frame is a gate. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentSpectrumRecovery
namespace ConditionalFamily
variable {α I : Type*} [Fintype α] [DecidableEq α] [Fintype I]
variable (F : ConditionalFamily I α)

theorem sectorRay_sum_one
    (hsimple : ∀ A B : BipartiteMatrix α,
      (∀ i, A*F.operator i=F.operator i*A) →
      (∀ i, B*F.operator i=F.operator i*B) → A*B=B*A) :
    (∑ q : F.AxisClass, (F.sectorRay q false+F.sectorRay q true))=1 := by
  simp only [F.sectorRay_pair_sum]
  ext ⟨a,s⟩ ⟨b,t⟩
  have he := congrArg (fun M : Matrix α α ℂ => M s t) (F.totalSupport_eq_one hsimple)
  have he' : (∑ q : F.AxisClass, F.classSupport q s t)=(1 : Matrix α α ℂ) s t := by
    simpa only [totalSupport,Matrix.sum_apply] using he
  simp only [Matrix.sum_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,← Finset.mul_sum,he']
  by_cases hab : a=b <;> by_cases hst : s=t <;> simp [Matrix.one_apply,hab,hst]

theorem common_eigenvector_sectorRay
    (hsimple : ∀ A B : BipartiteMatrix α,
      (∀ i, A*F.operator i=F.operator i*A) →
      (∀ i, B*F.operator i=F.operator i*B) → A*B=B*A)
    (v : Bool × α → ℂ) (hv : v ≠ 0) (r : I → ℝ)
    (heigen : ∀ i, (F.operator i).mulVec v=(r i : ℂ) • v) :
    ∃ q : F.AxisClass, ∃ b : Bool, (F.sectorRay q b).mulVec v=v := by
  classical
  have hR (i : I) : rayOuter v*F.operator i=F.operator i*rayOuter v :=
    (rayOuter_commute_of_real_eigen _ (F.operator_hermitian i) v (r i) (heigen i)).symm
  obtain ⟨q,b,hqb⟩ : ∃ q : F.AxisClass, ∃ b : Bool, (F.sectorRay q b).mulVec v ≠ 0 := by
    by_contra hn
    push Not at hn
    have he : (∑ q : F.AxisClass, (F.sectorRay q false+F.sectorRay q true)).mulVec v=0 := by
      rw [Matrix.sum_mulVec]
      simp only [Matrix.add_mulVec,hn,add_zero,Finset.sum_const_zero]
    rw [F.sectorRay_sum_one hsimple,Matrix.one_mulVec] at he
    exact hv he
  refine ⟨q,b,?_⟩
  exact (projection_ray_dichotomy v hv (F.sectorRay q b) (F.sectorRay_square q b)
    (hsimple _ _ (F.sectorRay_commute q b) hR)).resolve_left hqb

end ConditionalFamily

theorem frame_columns_orthogonal (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) (b : Bool) :
    (∑ a : Bool, star (V.conjTranspose a b)*V.conjTranspose a (!b))=0 := by
  have h := congrArg (fun M : Matrix Bool Bool ℂ => M b (!b)) hV
  cases b <;> simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h

/-- Every nonzero unary slice of an actual circuit column has a nonzero
orthogonal slice from another computational column of that same circuit. -/
theorem coherent_finiteQ_paired_slices {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (U : QMatrix (n+1)) (hU : U*U.conjTranspose=1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1))
    (j : Fin (n+1)) (x : Bits (n+1)) (s : Bits n) :
    ∃ y : Bits (n+1), ∃ t : Bits n,
      (fun a : Bool => U (splitAt j (a,t)) y) ≠ 0 ∧
      (∑ a : Bool, star (U (splitAt j (a,s)) x)*U (splitAt j (a,t)) y)=0 := by
  obtain ⟨F,hF⟩ := coherent_finiteQ_conditionalFamily_at hfilter hcoh hf U hU hu j
  have hsimple : ∀ A B : BipartiteMatrix (Bits n),
      (∀ i, A*F.operator i=F.operator i*A) →
      (∀ i, B*F.operator i=F.operator i*B) → A*B=B*A := by
    intro A B hA hB
    apply reindexed_bitInvolution_commutant_commutative (splitAt j) U hU A B
    · intro i
      simpa only [← hF i] using hA i
    · intro i
      simpa only [← hF i] using hB i
  let v : Bool × Bits n → ℂ := fun p => U (splitAt j p) x
  have hv : v ≠ 0 := reindexed_unitary_column_ne_zero (splitAt j) U hU x
  obtain ⟨q,b,hfix⟩ := F.common_eigenvector_sectorRay hsimple v hv
    (fun i => if x i then -1 else 1) (by
      intro i
      rw [hF i]
      exact reindexed_unitary_column_real_eigen (splitAt j) U hU x i)
  have hS : F.classSupport q ≠ 0 := by
    intro hz
    have hJ : F.sectorRay q b=0 := by simp [ConditionalFamily.sectorRay,hz]
    rw [hJ,Matrix.zero_mulVec] at hfix
    exact hv hfix.symm
  obtain ⟨y,hy⟩ := reindexed_nonzero_commutant_projection_fixes_column (splitAt j) U hU
    (F.sectorRay q (!b)) (F.sectorRay_nonzero q (!b) hS) (F.sectorRay_square q (!b))
    (by intro i; simpa only [← hF i] using F.sectorRay_commute q (!b) i)
  obtain ⟨w,hw⟩ := F.sectorRay_fixed_product q b v hfix
  obtain ⟨w',hw'⟩ := F.sectorRay_fixed_product q (!b) (fun p => U (splitAt j p) y) hy
  have hyne := reindexed_unitary_column_ne_zero (splitAt j) U hU y
  obtain ⟨p,hp⟩ : ∃ p : Bool × Bits n, U (splitAt j p) y ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hyne (funext hn)
  refine ⟨y,p.2,?_,?_⟩
  · intro hz
    exact hp (congrFun hz p.1)
  · change (∑ a : Bool, star (v (a,s))*U (splitAt j (a,p.2)) y)=0
    simp only [hw,hw']
    calc
      _ = (star (w s)*w' p.2)*
          ∑ a : Bool, star ((F.frame (F.representative q)).conjTranspose a b)*
            (F.frame (F.representative q)).conjTranspose a (!b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [star_mul]
        ring
      _ = 0 := by rw [frame_columns_orthogonal _ (F.unitary _) b,mul_zero]

end AmplitudeNorm.CoherentControlRecovery
