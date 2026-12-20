import AmplitudeNorm.PhysicalBoundaryFlows

namespace AmplitudeNorm.PhysicalWireRelabeling
open PhysicalFlowClosure
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable local instance (n : ℕ) : NormedAlgebra ℝ (QMatrix n) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M
noncomputable local instance (n : ℕ) : NormedAlgebra ℚ (QMatrix n) :=
  NormedAlgebra.restrictScalars ℚ ℝ (QMatrix n)

/-- Reordering boundary ports is not a native SWAP gate. -/
def bitsPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun := fun x => x ∘ e
  invFun := fun x => x ∘ e.symm
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

noncomputable def permute {n : ℕ} (e : Equiv.Perm (Fin n)) (M : QMatrix n) : QMatrix n :=
  M.submatrix (bitsPerm e) (bitsPerm e)

@[simp] theorem permute_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (M : QMatrix n) (y x : Bits n) :
    permute e M y x = M (y ∘ e) (x ∘ e) := rfl

noncomputable def permuteRingHom {n : ℕ} (e : Equiv.Perm (Fin n)) : QMatrix n →+* QMatrix n where
  toFun := permute e
  map_one' := by
    classical
    ext y x
    simp only [permute,Matrix.submatrix_apply,Matrix.one_apply,(bitsPerm e).injective.eq_iff]
  map_mul' := fun A B => (Matrix.submatrix_mul_equiv A B (bitsPerm e) (bitsPerm e) (bitsPerm e)).symm
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem continuous_permute {n : ℕ} (e : Equiv.Perm (Fin n)) : Continuous (permute e : QMatrix n → QMatrix n) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro x
  change Continuous (fun M : QMatrix n => M (y ∘ e) (x ∘ e))
  exact (continuous_apply _).comp (continuous_apply _)

theorem permute_mem_closure {G : Library} {n : ℕ} (e : Equiv.Perm (Fin n))
    {M : QMatrix n} (hM : M ∈ physicalClosure G n) : permute e M ∈ physicalClosure G n := by
  have h := image_closure_subset_closure_image (continuous_permute e) (Set.mem_image_of_mem (permute e) hM)
  apply (closure_mono ?_) h
  rintro N ⟨A,⟨T,c,hc,rfl⟩,rfl⟩
  refine ⟨LiveWireNetwork.reindex T e e,c,hc,?_⟩
  ext y x
  simp only [Matrix.smul_apply,LiveWireNetwork.reindex_matrix,permute_apply]

theorem permute_generator {G : Library} {n : ℕ} (e : Equiv.Perm (Fin n))
    {X : QMatrix n} (hX : X ∈ physicalLie G n) : permute e X ∈ physicalLie G n := by
  intro t
  have he : t • permute e X = permute e (t • X) := rfl
  have hm := NormedSpace.map_exp (permuteRingHom e) (continuous_permute e) (t • X)
  change permute e (NormedSpace.exp (t • X)) = NormedSpace.exp (permute e (t • X)) at hm
  rw [he,← hm]
  exact permute_mem_closure e (hX t)

/-- Exact entry support of an isolated joint weight. -/
def Supports {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n) : Prop :=
  ∀ y x, X y x ≠ 0 → ∀ j, JointWeightProjection.Matches (p j) (y j) (x j)

theorem jointPart_supports {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n) :
    Supports p (JointWeightProjection.jointPart Finset.univ p X) := by
  intro y x h j
  by_contra hj
  apply h
  simp only [JointWeightProjection.jointPart]
  split_ifs with hh
  · exact (hj (hh j (Finset.mem_univ j))).elim
  · rfl

theorem permute_supports {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n)
    (e : Equiv.Perm (Fin n)) (hX : Supports p X) :
    Supports (p ∘ e) (permute e.symm X) := by
  intro y x h j
  have hh := hX (y ∘ e.symm) (x ∘ e.symm) h (e j)
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hh

/-- Move one genuinely active wire to position zero; another active wire remains.
This changes ordered boundaries, never assumes a physical permutation gate. -/
theorem exists_first_component {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter) :
    ∃ n, ∃ X : QMatrix (1+n), ∃ p : Fin (1+n) → Option Bool,
      X ∈ physicalLie G (1+n) ∧ Supports p X ∧
      ∃ y x : Bits (1+n), X y x ≠ 0 ∧
      ∃ v w : Bool, ∃ k : Fin (1+n), k ≠ 0 ∧ p 0 = some v ∧ p k = some w := by
  obtain ⟨n,X,y,x,hX,he,j,k,hjk,hj,hk,hY,hYe⟩ :=
    JointWeightProjection.exists_physical_joint_component hG hf
  let e : Equiv.Perm (Fin (1+n)) := Equiv.swap 0 j
  let p := JointWeightProjection.entryPattern y x
  let Y := JointWeightProjection.jointPart Finset.univ p X
  refine ⟨n,permute e.symm Y,p ∘ e,permute_generator e.symm hY,
    permute_supports p Y e (jointPart_supports p X),y ∘ e,x ∘ e,?_,y j,y k,e.symm k,?_,?_,?_⟩
  · simpa [permute_apply,e,Function.comp_def] using hYe
  · intro h
    have heq := congrArg e h
    simp only [Equiv.apply_symm_apply] at heq
    have hzero : e 0 = j := by simp [e]
    exact hjk (heq.trans hzero).symm
  · simp [p,e,JointWeightProjection.entryPattern,hj]
  · simp [p,JointWeightProjection.entryPattern,hk,Function.comp_def]

end AmplitudeNorm.PhysicalWireRelabeling
