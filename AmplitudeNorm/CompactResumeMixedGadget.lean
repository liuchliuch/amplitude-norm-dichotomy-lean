import AmplitudeNorm.CompactUnaryAxisAction
import AmplitudeNorm.CompactAxisNative

/-! Literal mixed input-output contractions built only from actual states,
adjoint effects, tensor, composition and boundary renaming. -/
noncomputable section
namespace AmplitudeNorm.CompactMixedResume
open CircuitTensor CompactBoundary CompactAxis CompactUnary

/-- Pin all but one output, preserving one open input. -/
def unaryContract {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+1) ≃ Fin n) :
    Gadget (DaggerLibrary.library G) 1 1 :=
  GadgetComposition.compose (inputContract T P inputOrder)
    (LiveWireNetwork.rewire
      (GadgetTensor.tensor (productEffect r Q) (GadgetNetwork.identity _ 1))
      outputOrder (Equiv.refl _))

/-- Exact open-input tensor coefficients with all pinned boundaries explicit. -/
theorem unaryContract_matrix {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+1) ≃ Fin n)
    (y : Bits 1) (b : Bits 1) :
    (unaryContract T P Q inputOrder outputOrder).matrix y b =
      ∑ a : Bits r, ∑ x : Bits p,
        T.matrix (join a y ∘ outputOrder.symm) (join x b ∘ inputOrder.symm) *
          (∏ i, star ((Q i).matrix (fun _ => a i) Fin.elim0)) *
          ∏ i, (P i).matrix (fun _ => x i) Fin.elim0 := by
  classical
  rw [unaryContract, GadgetComposition.compose_matrix, Matrix.mul_apply,
    ← Equiv.sum_comp (splitBoundaryEquiv outputOrder)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [LiveWireNetwork.rewire_matrix, GadgetTensor.tensor_matrix,
    GadgetNetwork.identity_matrix, GadgetTensor.matrixTensor, productEffect_matrix, splitBoundaryEquiv,
    Equiv.coe_fn_mk, Function.comp_def, Equiv.symm_apply_apply]
  simp only [join, left, Function.Embedding.coeFn_mk, Fin.append_left]
  simp only [Matrix.one_apply, join, right,
    Function.Embedding.coeFn_mk, Fin.append_right]
  have hz : (fun x : Fin 1 => y ((Equiv.refl (Fin (0+1))) (Fin.natAdd 0 x))) = y := by
    funext i
    apply congrArg y
    apply Fin.ext
    simp
  rw [hz]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true, mul_one, inputContract_matrix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Function.comp_def, join]
    ring
  · intro c hc hcy
    simp [Ne.symm hcy]
  · simp


/-- The pinned positions are exactly the complement of the retained position. -/
def otherSingleEquiv {n p : ℕ} (order : Fin (p+1) ≃ Fin n) :
    Fin p ≃ {k : Fin n // k ≠ order (right p 1 0)} := by
  classical
  let f : Fin p → {k : Fin n // k ≠ order (right p 1 0)} := fun k =>
    ⟨order (left p 1 k), by
      intro he
      have hv := congrArg Fin.val (order.injective he)
      simp only [left, right, Function.Embedding.coeFn_mk, Fin.val_castAdd,
        Fin.val_natAdd, Fin.val_zero, add_zero] at hv
      exact (Nat.ne_of_lt k.isLt) hv⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    apply (left p 1).injective
    apply order.injective
    exact congrArg Subtype.val hab
  · intro k
    have hn : order.symm k.val ≠ right p 1 0 := by
      intro he
      apply k.property
      exact (order.apply_symm_apply k.val).symm.trans (congrArg order he)
    have hv : (order.symm k.val).val < p := by
      have hb := (order.symm k.val).isLt
      have hne : (order.symm k.val).val ≠ p := by
        intro he
        apply hn
        apply Fin.ext
        simpa [right] using he
      omega
    refine ⟨⟨(order.symm k.val).val,hv⟩,?_⟩
    apply Subtype.ext
    change order (left p 1 _) = k.val
    have he : left p 1 ⟨(order.symm k.val).val,hv⟩ = order.symm k.val := Fin.ext rfl
    rw [he, Equiv.apply_symm_apply]

@[simp] theorem otherSingleEquiv_val {n p : ℕ} (order : Fin (p+1) ≃ Fin n) (k : Fin p) :
    (otherSingleEquiv order k).val = order (left p 1 k) := rfl

/-- The output and input spectators are the literal other Choi ports. -/
def otherMixedEquiv {n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin n) (outputOrder : Fin (r+1) ≃ Fin n) :
    Fin r ⊕ Fin p ≃ OtherMixedPorts (outputOrder (right r 1 0)) (inputOrder (right p 1 0)) :=
  (Equiv.sumCongr (otherSingleEquiv outputOrder) (otherSingleEquiv inputOrder)).trans
  { toFun := Sum.elim
      (fun k => ⟨.inl k.val, by simpa using k.property, Sum.inl_ne_inr⟩)
      (fun k => ⟨.inr k.val, Sum.inr_ne_inl, by simpa using k.property⟩)
    invFun := fun k => match k with
      | ⟨.inl q,hq⟩ => .inl ⟨q,fun he => hq.1 (congrArg Sum.inl he)⟩
      | ⟨.inr q,hq⟩ => .inr ⟨q,fun he => hq.2 (congrArg Sum.inr he)⟩
    left_inv := by intro k; cases k <;> rfl
    right_inv := by rintro ⟨k,hk⟩; cases k <;> rfl }

@[simp] theorem otherMixedEquiv_inl_val {n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin n) (outputOrder : Fin (r+1) ≃ Fin n) (k : Fin r) :
    (otherMixedEquiv inputOrder outputOrder (.inl k)).val = .inl (outputOrder (left r 1 k)) := rfl

@[simp] theorem otherMixedEquiv_inr_val {n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin n) (outputOrder : Fin (r+1) ≃ Fin n) (k : Fin p) :
    (otherMixedEquiv inputOrder outputOrder (.inr k)).val = .inr (inputOrder (left p 1 k)) := rfl

/-- Reindexing the native mixed coefficients does not change any entry. -/
theorem mixedCoefficients_order {n p r : ℕ} (U : QMatrix n)
    (inputOrder : Fin (p+1) ≃ Fin n) (outputOrder : Fin (r+1) ≃ Fin n)
    (a b : Fin 2) (z : Fin r ⊕ Fin p → Bool) :
    mixedCoefficients U (outputOrder (right r 1 0)) (inputOrder (right p 1 0)) a b
      (z ∘ (otherMixedEquiv inputOrder outputOrder).symm) =
    U (join (fun k => z (.inl k)) (unaryFin a) ∘ outputOrder.symm)
      (join (fun k => z (.inr k)) (unaryFin b) ∘ inputOrder.symm) := by
  let y := join (fun k => z (.inl k)) (unaryFin a) ∘ outputOrder.symm
  let x := join (fun k => z (.inr k)) (unaryFin b) ∘ inputOrder.symm
  have hy : y (outputOrder (right r 1 0)) = finTwoEquiv a := by
    simp [y,Function.comp_def,join,right,unaryFin,unaryBits]
  have hx : x (inputOrder (right p 1 0)) = finTwoEquiv b := by
    simp [x,Function.comp_def,join,right,unaryFin,unaryBits]
  have he : (fun q : OtherMixedPorts (outputOrder (right r 1 0)) (inputOrder (right p 1 0)) =>
      Sum.elim y x q.val) = z ∘ (otherMixedEquiv inputOrder outputOrder).symm := by
    funext q
    obtain ⟨k,rfl⟩ := (otherMixedEquiv inputOrder outputOrder).surjective q
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    cases k <;> simp [y,x,Function.comp_def,join,left]
  have h := mixedCoefficients_recover U (outputOrder (right r 1 0)) (inputOrder (right p 1 0)) y x
  rwa [hy,hx,Equiv.symm_apply_apply,Equiv.symm_apply_apply,he] at h

/-- Homogeneous contraction is invariant under a literal boundary relabeling. -/
theorem boundaryContract_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (v : (β → Bool) → ℂ) (p : β → ℂ × ℂ) :
    boundaryContract v p =
      boundaryContract (fun z => v (z ∘ e.symm)) (fun i => p (e i)) := by
  classical
  unfold boundaryContract
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  apply Finset.sum_congr rfl
  intro z hz
  change v (z ∘ e.symm) * _ = v (z ∘ e.symm) * _
  congr 1
  rw [← e.prod_comp]
  simp

/-- Literal coefficients of the physical mixed contraction. -/
theorem unaryContract_homogeneous {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+1) ≃ Fin n)
    (a b : Fin 2) :
    finUnary (unaryContract T P Q inputOrder outputOrder).matrix a b =
      boundaryContract (fun z : Fin r ⊕ Fin p → Bool =>
        T.matrix (join (fun i => z (.inl i)) (unaryFin a) ∘ outputOrder.symm)
          (join (fun i => z (.inr i)) (unaryFin b) ∘ inputOrder.symm))
        (fun i => (boundaryWeights P Q i false, boundaryWeights P Q i true)) := by
  change (unaryContract T P Q inputOrder outputOrder).matrix (unaryFin a) (unaryFin b) = _
  rw [unaryContract_matrix]
  unfold boundaryContract
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin r) (Fin p) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    boundaryWeights, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro x hx
  have ho : (∏ i, if u i then star ((Q i).matrix (fun _ => true) Fin.elim0)
      else star ((Q i).matrix (fun _ => false) Fin.elim0)) =
      ∏ i, star ((Q i).matrix (fun _ => u i) Fin.elim0) := by
    apply Finset.prod_congr rfl
    intro i hi
    cases u i <;> rfl
  have hi : (∏ i, if x i then (P i).matrix (fun _ => true) Fin.elim0
      else (P i).matrix (fun _ => false) Fin.elim0) =
      ∏ i, (P i).matrix (fun _ => x i) Fin.elim0 := by
    apply Finset.prod_congr rfl
    intro i hi
    cases x i <;> rfl
  let c : ℂ := T.matrix (join u (unaryFin a) ∘ outputOrder.symm)
    (join x (unaryFin b) ∘ inputOrder.symm)
  exact (mul_assoc c _ _).trans
    (congrArg (fun w : ℂ => c * w) (congrArg₂ (fun q t : ℂ => q*t) ho hi).symm)

/-- Exact equality with the symbolic mixed contraction, including the physical
adjoint conjugation on every output boundary. -/
theorem unaryContract_eq_mixedContract {G : Library} {n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) n n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin n) (outputOrder : Fin (r+1) ≃ Fin n) :
    finUnary (unaryContract T P Q inputOrder outputOrder).matrix =
      mixedContract T.matrix (outputOrder (right r 1 0)) (inputOrder (right p 1 0))
        (fun q => (boundaryWeights P Q ((otherMixedEquiv inputOrder outputOrder).symm q) false,
          boundaryWeights P Q ((otherMixedEquiv inputOrder outputOrder).symm q) true)) := by
  ext a b
  rw [unaryContract_homogeneous]
  unfold mixedContract boundaryMatrix
  rw [boundaryContract_reindex (otherMixedEquiv inputOrder outputOrder)]
  simp only [Equiv.symm_apply_apply]
  congr 1
  funext z
  exact (mixedCoefficients_order T.matrix inputOrder outputOrder a b z).symm

end AmplitudeNorm.CompactMixedResume
