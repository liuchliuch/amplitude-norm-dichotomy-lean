import AmplitudeNorm.CompactBoundarySpecialization

noncomputable section
namespace AmplitudeNorm.CompactBoundary
open CircuitTensor MvPolynomial StateTensorPolynomial TensorFactorMinor

/-- The boundary tensor only reorders original output/input variables. -/
def boundaryPortsEquiv {m n r : ℕ} (order : Fin (r+2) ≃ Fin n) :
    Bool ⊕ (Fin r ⊕ Fin m) ≃ Fin n ⊕ Fin m :=
  (Equiv.sumAssoc Bool (Fin r) (Fin m)).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm Bool (Fin r)) (Equiv.refl (Fin m))).trans
      (Equiv.sumCongr
        (((Equiv.sumCongr (Equiv.refl (Fin r)) finTwoEquiv.symm).trans finSumFinEquiv).trans order)
        (Equiv.refl (Fin m))))

@[simp] theorem boundaryPortsEquiv_retained {m n r : ℕ} (order : Fin (r+2) ≃ Fin n) (b : Bool) :
    boundaryPortsEquiv (m := m) order (.inl b) = .inl (order (right r 2 (finTwoEquiv.symm b))) := rfl
@[simp] theorem boundaryPortsEquiv_output {m n r : ℕ} (order : Fin (r+2) ≃ Fin n) (i : Fin r) :
    boundaryPortsEquiv (m := m) order (.inr (.inl i)) = .inl (order (left r 2 i)) := rfl
@[simp] theorem boundaryPortsEquiv_input {m n r : ℕ} (order : Fin (r+2) ≃ Fin n) (i : Fin m) :
    boundaryPortsEquiv (m := m) order (.inr (.inr i)) = .inr i := rfl

/-- Tensor-polynomial transport under arbitrary coordinate equivalence. -/
theorem tensorPolynomial_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (v : (β → Bool) → ℂ) :
    tensorPolynomial (fun s : α → Bool => v (s ∘ e.symm)) =
      rename e.symm (tensorPolynomial v) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_rename, ProductTensorPolynomials.eval_tensorPolynomial,
    ProductTensorPolynomials.eval_tensorPolynomial,
    ← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  apply Finset.sum_congr rfl
  intro s hs
  change v (s ∘ e.symm) * _ = v (s ∘ e.symm) * _
  congr 1
  rw [← Equiv.prod_comp e]
  simp

theorem boundaryTensor_choi {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (order : Fin (r+2) ≃ Fin n) :
    boundaryTensor T order = fun s =>
      ChoiInputSpecialization.choiTensor T.matrix (s ∘ (boundaryPortsEquiv order).symm) := by
  funext s
  unfold boundaryTensor ChoiInputSpecialization.choiTensor
  congr 1
  · funext i
    obtain ⟨j, rfl⟩ := order.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_left]
      have he : (boundaryPortsEquiv (m := m) order).symm (.inl (order (left r 2 k))) = .inr (.inl k) :=
        (boundaryPortsEquiv order).symm_apply_eq.mpr (boundaryPortsEquiv_output order k).symm
      exact congrArg s he.symm
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_right]
      have he : (boundaryPortsEquiv (m := m) order).symm (.inl (order (right r 2 k))) = .inl (finTwoEquiv k) := by
        apply (boundaryPortsEquiv order).symm_apply_eq.mpr
        simp
      exact congrArg s he.symm

theorem boundaryTensor_polynomial {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (order : Fin (r+2) ≃ Fin n) :
    tensorPolynomial (boundaryTensor T order) =
      rename (boundaryPortsEquiv order).symm
        (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) := by
  rw [boundaryTensor_choi, tensorPolynomial_equiv]

/-- Transporting coordinates commutes with leaving the first two variables live. -/
theorem keepTwo_rename_equiv {ι τ : Type*} (e : Bool ⊕ τ ≃ ι)
    (P : MvPolynomial ι ℂ) (z : ι → ℂ) :
    SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true) (z ∘ e)
      (rename e.symm P) =
    SymbolicMinorSpecialization.keepTwo (e (.inl false)) (e (.inl true)) z P := by
  have he : (SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true) (z ∘ e)).comp
      (rename e.symm).toRingHom =
      SymbolicMinorSpecialization.keepTwo (e (.inl false)) (e (.inl true)) z := by
    ext i
    · simp
    · obtain ⟨j, rfl⟩ := e.surjective i
      cases j with
      | inl b => cases b <;> simp [SymbolicMinorSpecialization.keepTwo, e.injective.eq_iff]
      | inr k => simp [SymbolicMinorSpecialization.keepTwo, e.injective.eq_iff]
  exact DFunLike.congr_fun he P

/-- Evaluating the remaining coefficients of a symbolic determinant is the
same operation as keeping its two variables and substituting all others. -/
theorem eval_symbolicDet_keepTwo {τ : Type*} (P : MvPolynomial (Bool ⊕ τ) ℂ)
    (z : Bool ⊕ τ → ℂ) :
    eval (z ∘ Sum.inr) (symbolicDet P) =
      BinaryCoefficients.polynomialDet
        (SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true) z P) := by
  have he : (MvPolynomial.map (eval (z ∘ Sum.inr))).comp
      (sumAlgEquiv ℂ Bool τ).toRingEquiv.toRingHom =
      SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true) z := by
    ext i
    · simp [SymbolicMinorSpecialization.keepTwo]
    · cases i with
      | inl b => cases b <;> simp [SymbolicMinorSpecialization.keepTwo]
      | inr k => simp [SymbolicMinorSpecialization.keepTwo]
  rw [symbolicDet, ← BinaryCoefficients.polynomialDet_map]
  exact congrArg BinaryCoefficients.polynomialDet (DFunLike.congr_fun he P)

/-- Nonzero named-output minors survive arbitrary coordinate reorderings. -/
theorem symbolicDet_rename_ne_zero {ι τ : Type*} (e : Bool ⊕ τ ≃ ι)
    (P : MvPolynomial ι ℂ)
    (h : symbolicMinor (e (.inl false)) (e (.inl true))
      (e.injective.ne (by simp)) P ≠ 0) :
    symbolicDet (rename e.symm P) ≠ 0 := by
  intro hz
  apply h
  apply MvPolynomial.funext
  intro t
  classical
  let z : ι → ℂ := fun i => if hi : i ≠ e (.inl false) ∧ i ≠ e (.inl true) then t ⟨i,hi⟩ else 0
  have ht : (fun k : {i : ι // i ≠ e (.inl false) ∧ i ≠ e (.inl true)} => z k.val) = t := by
    funext k
    simp [z, k.property]
  rw [map_zero, ← ht, ← SymbolicMinorSpecialization.polynomialDet_keepTwo,
    ← keepTwo_rename_equiv e P z, ← eval_symbolicDet_keepTwo, hz, map_zero]

theorem boundaryTensor_symbolicDet_ne_zero {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (order : Fin (r+2) ≃ Fin n)
    (h : symbolicMinor
      ((boundaryPortsEquiv (m := m) order) (.inl false))
      ((boundaryPortsEquiv (m := m) order) (.inl true))
      ((boundaryPortsEquiv order).injective.ne (by simp))
      (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) ≠ 0) :
    symbolicDet (tensorPolynomial (boundaryTensor T order)) ≠ 0 := by
  rw [boundaryTensor_polynomial]
  exact symbolicDet_rename_ne_zero (boundaryPortsEquiv order) _ h

/-- User-facing port version: the original Choi minor at exactly the two
retained output wires supplies the required nonzero homogeneous determinant. -/
theorem boundaryTensor_symbolicDet_ne_zero_of_ports {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (order : Fin (r+2) ≃ Fin n)
    (i j : Fin n) (hi : order (right r 2 0) = i) (hj : order (right r 2 1) = j)
    (hij : i ≠ j)
    (h : symbolicMinor (Sum.inl i : Fin n ⊕ Fin m) (Sum.inl j)
      (Sum.inl_injective.ne hij)
      (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) ≠ 0) :
    symbolicDet (tensorPolynomial (boundaryTensor T order)) ≠ 0 := by
  apply boundaryTensor_symbolicDet_ne_zero
  subst i
  subst j
  exact h

end AmplitudeNorm.CompactBoundary
