import AmplitudeNorm.ThreeWireControlRecoveryComplexGeneration

/-! Pinning and adjoint covariance in one fixed diagonal unary frame.
These statements do not infer any native real form from unary real control. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open CircuitUnitarity PhysicalFlowClosure PhysicalBoundaryFlows FramedPhysicalPairing
open ConditionalHopping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m n : ℕ}

theorem frame_injective (D : DiagonalUnaryFrame) :
    Function.Injective (D.conjugate : QMatrix n → QMatrix n) := by
  intro M N h
  ext y x
  rw [D.entry_of_conjugate M y x, D.entry_of_conjugate N y x, h]

theorem frame_zero (D : DiagonalUnaryFrame) : D.conjugate (0 : QMatrix n) = 0 := by
  ext y x
  simp [DiagonalUnaryFrame.conjugate]

/-- Computational spectators have exactly cancelling frame phases. -/
theorem frame_pin (D : DiagonalUnaryFrame) (p : Fin m ↪ Fin n) (base : Bits n)
    (M : QMatrix n) :
    D.conjugate (pinMatrix p base M) = pinMatrix p base (D.conjugate M) := by
  ext y x
  have hout : SameOutside p (fillPorts p base y) (fillPorts p base x) := by
    intro i hi
    rw [fillPorts_off_port _ _ _ _ hi, fillPorts_off_port _ _ _ _ hi]
  have hphase := D.phase_selected p (fillPorts p base y) (fillPorts p base x) hout
  have hy : fillPorts p base y ∘ p = y := by funext j; exact fillPorts_on_port _ _ _ _
  have hx : fillPorts p base x ∘ p = x := by funext j; exact fillPorts_on_port _ _ _ _
  rw [hy, hx] at hphase
  change star (D.tensorEntry y) * M (fillPorts p base y) (fillPorts p base x) * D.tensorEntry x =
    star (D.tensorEntry (fillPorts p base y)) * M (fillPorts p base y) (fillPorts p base x) *
      D.tensorEntry (fillPorts p base x)
  calc
    _ = (star (D.tensorEntry y) * D.tensorEntry x) * M (fillPorts p base y) (fillPorts p base x) := by ring
    _ = _ := by rw [← hphase]; ring

theorem frame_adjoint (D : DiagonalUnaryFrame) (M : QMatrix n) :
    D.conjugate M.conjTranspose = (D.conjugate M).conjTranspose := by
  simp only [D.conjugate_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem framed_adjoint_generator (D : DiagonalUnaryFrame) {G : Library} {M : QMatrix n}
    (hM : M ∈ framedLie D G n) : M.conjTranspose ∈ framedLie D G n := by
  obtain ⟨X, hX, rfl⟩ := hM
  exact ⟨X.conjTranspose, PhysicalTensorFlows.adjoint_generator hX, frame_adjoint D X⟩

/-- The exact nilpotent pinning theorem transports through the SAME diagonal
frame. This does not require approximants themselves to have real entries. -/
theorem framed_pin_nilpotent_generator (D : DiagonalUnaryFrame) {G : Library}
    (p : Fin m ↪ Fin n) (base : Bits n) {M : QMatrix n}
    (hM : M ∈ framedLie D G n) (hsq : M * M = 0)
    (hpin : pinMatrix p base M * pinMatrix p base M = 0) :
    pinMatrix p base M ∈ framedLie D G m := by
  obtain ⟨X, hX, he⟩ := hM
  change D.conjugate X = M at he
  have hXsq : X * X = 0 := by
    apply frame_injective D
    rw [D.conjugate_mul, he, hsq, frame_zero]
  have hXpin : pinMatrix p base X * pinMatrix p base X = 0 := by
    apply frame_injective D
    rw [D.conjugate_mul, frame_pin, he, hpin, frame_zero]
  refine ⟨pinMatrix p base X, pin_nilpotent_generator p base hX hXsq hXpin, ?_⟩
  change D.conjugate (pinMatrix p base X) = pinMatrix p base M
  rw [frame_pin, he]

theorem framed_pin_product_generator (D : DiagonalUnaryFrame) {G : Library}
    (p : Fin m ↪ Fin n) (A : Fin n → Matrix Bool Bool ℂ)
    (hA : productMatrix A ∈ framedLie D G n)
    (hoff : ∀ i, i ∉ Set.range p → A i false false = 1)
    (j : Fin m) (hj : A (p j) * A (p j) = 0) :
    productMatrix (A ∘ p) ∈ framedLie D G m := by
  have hfull := productMatrix_square_zero A (p j) hj
  have hsmall := productMatrix_square_zero (A ∘ p) j hj
  have hp := pin_product p A hoff
  have h := framed_pin_nilpotent_generator D p (fun _ => false) hA hfull (by rw [hp]; exact hsmall)
  rwa [hp] at h

theorem framed_pairXX_of_lowerX (D : DiagonalUnaryFrame) {G : Library}
    (h : lowerX ∈ framedLie D G 2) : pairXX ∈ framedLie D G 2 := by
  rw [← lowerX_add_adjoint]
  exact (framedLie D G 2).add_mem h (framed_adjoint_generator D h)

theorem framed_pairXX_of_pinned_product (D : DiagonalUnaryFrame) {G : Library}
    (p : Fin 2 ↪ Fin n) (A : Fin n → Matrix Bool Bool ℂ) (hA : productMatrix A ∈ framedLie D G n)
    (h0 : A (p 0) = lower) (h1 : A (p 1) = localX)
    (hoff : ∀ i, i ∉ Set.range p → A i false false = 1) : pairXX ∈ framedLie D G 2 := by
  apply framed_pairXX_of_lowerX D
  have hz : A (p 0) * A (p 0) = 0 := by
    rw [h0]
    ext y x
    cases y <;> cases x <;> norm_num [lower, Matrix.mul_apply, Matrix.single_apply]
  have h := framed_pin_product_generator D p A hA hoff 0 hz
  have he : A ∘ p = ![lower, localX] := by funext i; fin_cases i <;> simp_all
  simpa only [he, lowerX] using h

theorem framed_pairXX_of_axis_product (D : DiagonalUnaryFrame) {G : Library}
    (A : Fin n → Matrix Bool Bool ℂ) (hA : productMatrix A ∈ framedLie D G n)
    (hZ : ∀ i, atSite i z ∈ framedLie D G n)
    (hX : ∀ i, atSite i localX ∈ framedLie D G n)
    (haxes : ∀ i, A i = 1 ∨ IsAxisFactor (A i))
    (p : Fin 2 ↪ Fin n) (h0 : A (p 0) ≠ 1) (h1 : A (p 1) ≠ 1) :
    pairXX ∈ framedLie D G 2 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => A i ≠ 1)
  let B : Fin n → Matrix Bool Bool ℂ := fun i => if i = p 0 ∨ i = p 1 then localX else z
  let C : Fin n → Matrix Bool Bool ℂ := fun i => if i ∈ S then B i else A i
  have hC : productMatrix C ∈ framedLie D G n := by
    apply replace_axis_factors _ hZ hX A B S hA
    intro i hi
    have hn : A i ≠ 1 := (Finset.mem_filter.mp hi).2
    refine ⟨(haxes i).resolve_left hn, ?_⟩
    dsimp [B]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hc0 : C (p 0) = localX := by simp [C, S, B, h0]
  have hc1 : C (p 1) = localX := by simp [C, S, B, h1]
  have hp : p 1 ≠ p 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (p.injective he)
  have hlower := lower_factor_mem _ C (p 0) (hZ (p 0)) hC hc0
  apply framed_pairXX_of_pinned_product D p (Function.update C (p 0) lower) hlower
  · simp
  · simpa [Function.update_of_ne hp] using hc1
  · intro i hi
    have hi0 : i ≠ p 0 := fun he => hi ⟨0, he.symm⟩
    have hi1 : i ≠ p 1 := fun he => hi ⟨1, he.symm⟩
    rw [Function.update_of_ne hi0]
    by_cases hs : i ∈ S
    · simp [C, hs, B, hi0, hi1, z, Matrix.diagonal_apply]
    · have ha : A i = 1 := by simpa [S] using hs
      simp [C, hs, ha]


open PauliCentralizer PauliAlgebra

theorem framed_pairXX_of_nonlocal_Pauli (D : DiagonalUnaryFrame) {G : Library} (a b : Bits n)
    (hP : X a * Z b ∈ framedLie D G n)
    (hs : 2 ≤ (pauliSupport (a,b)).card)
    (hZ : ∀ i, atSite i z ∈ framedLie D G n)
    (hX : ∀ i, atSite i localX ∈ framedLie D G n) :
    pairXX ∈ framedLie D G 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
  let p := pairPorts i j hij
  apply framed_pairXX_of_axis_product D (tensorAxis a b) (tensorAxis_mem _ a b hP)
    hZ hX (tensorAxis_cases a b) p
  · exact tensorAxis_ne_one a b i hi
  · exact tensorAxis_ne_one a b j hj


theorem framed_pairXX_of_real_nonlocal (D : DiagonalUnaryFrame) {G : Library} (M : QMatrix n)
    (hM : M ∈ framedLie D G n)
    (hreal : ∀ y x, (M y x).im = 0) (hnonlocal : M ∉ localPauliSpace n)
    (hZ : ∀ i, Z (siteBit i) ∈ framedLie D G n)
    (hX : ∀ i, X (siteBit i) ∈ framedLie D G n) :
    pairXX ∈ framedLie D G 2 := by
  obtain ⟨p, hs, hc, hp⟩ := exists_nonlocal_pauli_mem _ hX hZ hM hnonlocal
  have hr := pauliCoefficient_real M hreal p
  have he : ((pauliCoefficient M p).re : ℂ) = pauliCoefficient M p := by
    apply Complex.ext <;> simp [hr]
  have hcre : (pauliCoefficient M p).re ≠ 0 := by
    intro hz
    apply hc
    rw [← he, hz, Complex.ofReal_zero]
  have hp' : (pauliCoefficient M p).re • (X p.1 * Z p.2) ∈ framedLie D G n := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ((pauliCoefficient M p).re : ℂ) • (X p.1 * Z p.2) ∈ _
    rw [he]
    exact hp
  have hP := remove_real_coefficient _ _ hcre _ hp'
  exact framed_pairXX_of_nonlocal_Pauli D p.1 p.2 hP hs
    (fun i => (atSite_Z_eq i).symm ▸ hZ i) (fun i => (atSite_X_eq i).symm ▸ hX i)


end AmplitudeNorm.ThreeWireControlRecovery
