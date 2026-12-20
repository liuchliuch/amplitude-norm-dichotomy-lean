import AmplitudeNorm.ThreeWireControlRecoveryTensorNormalizer
import AmplitudeNorm.CompactUnaryActualPair
import AmplitudeNorm.CompactRecoveryFrameEasy
import AmplitudeNorm.FullSixWireControlRecoveryRealFrame

/-! Native physical availability and unary-to-three-wire promotion. The real
branch keeps the paper's common native projectively-real frame hypothesis. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping PauliCentralizer PauliAlgebra ThreeWireControlExtension
open CircuitUnitarity PhysicalFlowClosure FramedPhysicalPairing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

theorem lift_generator_any {G : Library} {m n : ℕ} (p : Fin m ↪ Fin n)
    {M : QMatrix m} (hM : M ∈ physicalLie G m) : liftMatrix p M ∈ physicalLie G n := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective p p.injective
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact lift_generator p hM

theorem framed_lift_any (D : DiagonalUnaryFrame) {G : Library} {m n : ℕ}
    (p : Fin m ↪ Fin n) {M : QMatrix m} (hM : M ∈ framedLie D G m) :
    liftMatrix p M ∈ framedLie D G n := by
  obtain ⟨X,hX,rfl⟩ := hM
  exact ⟨liftMatrix p X, lift_generator_any p hX, D.conjugate_lift p X⟩

theorem native_conjugate_generator {G : Library} (g : Fin G.gateCount)
    {M : QMatrix (G.arity g)} (hM : M ∈ physicalLie G (G.arity g)) :
    G.matrix g * M * (G.matrix g).conjTranspose ∈ physicalLie G (G.arity g) := by
  let u : (QMatrix (G.arity g))ˣ := ⟨G.matrix g, (G.matrix g).conjTranspose,
    G.right_unitary g, G.left_unitary g⟩
  have hu : G.matrix g ∈ physicalClosure G (G.arity g) := by
    simpa only [CompactUnary.nativeGadget_matrix] using actual_mem_closure (CompactUnary.nativeGadget G g)
  exact unit_conjugate_generator u hu (PhysicalTensorFlows.adjoint_mem_closure hu) hM

theorem framed_native_conjugate_generator (D : DiagonalUnaryFrame) {G : Library}
    (g : Fin G.gateCount) {M : QMatrix (G.arity g)} (hM : M ∈ framedLie D G (G.arity g)) :
    D.conjugate (G.matrix g) * M * (D.conjugate (G.matrix g)).conjTranspose ∈
      framedLie D G (G.arity g) := by
  obtain ⟨X,hX,he⟩ := hM
  change D.conjugate X = M at he
  refine ⟨G.matrix g * X * (G.matrix g).conjTranspose, native_conjugate_generator g hX, ?_⟩
  change D.conjugate (G.matrix g * X * (G.matrix g).conjTranspose) = _
  rw [D.conjugate_mul, D.conjugate_mul, he, frame_adjoint]

theorem physical_complex_three_of_nonlocal_any {G : Library}
    (h1 : ComplexControl (physicalLie G 1)) (M : QMatrix n)
    (hM : M ∈ physicalLie G n) (hnonlocal : M ∉ localPauliSpace n) :
    ComplexControl (physicalLie G 3) := by
  have hr : RealControl (physicalLie G 1) := fun M ht _ => h1 M ht
  have haxis := local_axes_of_unary (n := n) _ _ hr (fun p _ h => lift_generator_any p h)
  have hZ : ∀ i, Z (siteBit i) ∈ physicalLie G n := by
    intro i; rw [← atSite_Z_eq]; exact haxis i z (Or.inr (Or.inl rfl))
  have hX : ∀ i, X (siteBit i) ∈ physicalLie G n := by
    intro i; rw [← atSite_X_eq]; exact haxis i localX (Or.inl rfl)
  have hiAxis (a : Fin n) (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) :
      Complex.I • atSite a B ∈ physicalLie G n := by
    have h := lift_generator_any (unaryPort a)
      (h1 (Complex.I • atSite (0 : Fin 1) B)
        (by rw [Matrix.trace_smul, unary_axis_trace B hB, smul_zero]))
    rwa [PhysicalFlowClosure.lift_smul, atSite_lift] at h
  apply physical_complex_three_of_unary_XX h1
  apply pairXX_of_complex_nonlocal M hM hnonlocal hZ hX
  · intro i; rw [← atSite_Z_eq]; exact hiAxis i z (Or.inr (Or.inl rfl))
  · intro i; rw [← atSite_X_eq]; exact hiAxis i localX (Or.inl rfl)

theorem framed_real_three_of_nonlocal_any (D : DiagonalUnaryFrame) {G : Library}
    (h1 : RealControl (framedLie D G 1)) (M : QMatrix n) (hM : M ∈ framedLie D G n)
    (hreal : ∀ y x, (M y x).im = 0) (hnonlocal : M ∉ localPauliSpace n) :
    RealControl (framedLie D G 3) := by
  have haxis := local_axes_of_unary (n := n) _ _ h1 (fun p _ h => framed_lift_any D p h)
  have hZ : ∀ i, Z (siteBit i) ∈ framedLie D G n := by
    intro i; rw [← atSite_Z_eq]; exact haxis i z (Or.inr (Or.inl rfl))
  have hX : ∀ i, X (siteBit i) ∈ framedLie D G n := by
    intro i; rw [← atSite_X_eq]; exact haxis i localX (Or.inl rfl)
  exact framed_real_three_of_unary_XX D h1
    (framed_pairXX_of_real_nonlocal D M hM hreal hnonlocal hZ hX)

/-- Unary complex SL Lie control plus an original native entangler yields
full genuine three-wire complex control. All nonlocal witnesses are derived. -/
theorem complex_three_of_native_entangler {G : Library}
    (h1 : ComplexControl (physicalLie G 1)) (g : Fin G.gateCount)
    (hg : ¬ IsProductPreserving (G.matrix g)) : ComplexControl (physicalLie G 3) := by
  have hr : RealControl (physicalLie G 1) := fun M ht _ => h1 M ht
  have haxis := local_axes_of_unary (n := G.arity g) _ _ hr (fun p _ h => lift_generator_any p h)
  obtain ⟨i,hi⟩ := exists_nonlocal_conjugate (G.matrix g) (G.left_unitary g) (G.right_unitary g) hg
  rcases hi with hx | hz
  · exact physical_complex_three_of_nonlocal_any h1 _
      (native_conjugate_generator g (haxis i localX (Or.inl rfl))) hx
  · exact physical_complex_three_of_nonlocal_any h1 _
      (native_conjugate_generator g (haxis i z (Or.inr (Or.inl rfl)))) hz

theorem real_matrix_mul (A B : QMatrix n) (hA : ∀ y x, (A y x).im=0)
    (hB : ∀ y x, (B y x).im=0) : ∀ y x, ((A*B) y x).im=0 := by
  intro y x
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hA, hB]

theorem real_axis_entries (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) :
    ∀ y x, (B y x).im=0 := by
  intro y x
  rcases hB with rfl | rfl | rfl <;> cases y <;> cases x <;>
    norm_num [localX, localJ, z, lower, raise, Matrix.single_apply, Matrix.diagonal_apply]

theorem real_atSite_entries (i : Fin n) (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) :
    ∀ y x, (atSite i B y x).im=0 := by
  intro y x
  rw [atSite_apply]
  split_ifs <;> simp [real_axis_entries B hB]

/-- A scalar-real unitary conjugates real matrices to real matrices. The
normalizing phase cancels with its adjoint; no exact-real approximants are
inferred from real Lie containment. -/
theorem projectively_real_conjugate (U A : QMatrix n) (c : ℂ) (hc : c ≠ 0)
    (hU : ∀ y x, (c * U y x).im=0) (hA : ∀ y x, (A y x).im=0) :
    ∀ y x, ((U*A*U.conjTranspose) y x).im=0 := by
  let V := c • U
  have hV : ∀ y x, (V y x).im=0 := hU
  have hVt : ∀ y x, (V.conjTranspose y x).im=0 := by
    intro y x
    simp [Matrix.conjTranspose_apply, Complex.star_def, hV]
  have hR := real_matrix_mul (V*A) V.conjTranspose (real_matrix_mul V A hV hA) hVt
  have he : V*A*V.conjTranspose = (c*star c) • (U*A*U.conjTranspose) := by
    simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have hq : (c*star c) ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hqi : ((c*star c)⁻¹).im=0 := by
    have hh : (c*star c).im=0 := by simp [Complex.mul_im, Complex.star_def]; ring
    simp only [Complex.inv_im, hh, neg_zero, zero_div]
  have hback : U*A*U.conjTranspose = (c*star c)⁻¹ • (V*A*V.conjTranspose) := by
    rw [he, smul_smul, inv_mul_cancel₀ hq, one_smul]
  intro y x
  rw [hback]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, hqi, hR, mul_zero, zero_mul, add_zero]

/-- The real branch of the paper's unary-to-three-wire promotion lemma.
Native projective reality in ONE common frame is retained explicitly. -/
theorem real_three_of_native_entangler (D : DiagonalUnaryFrame) {G : Library}
    (h1 : RealControl (framedLie D G 1))
    (hNative : FullSixWireControlRecovery.NativeProjectivelyReal D G)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    RealControl (framedLie D G 3) := by
  let U := D.conjugate (G.matrix g)
  have hUl : U.conjTranspose*U=1 := by
    dsimp only [U]
    rw [← frame_adjoint, ← D.conjugate_mul, G.left_unitary, D.conjugate_one]
  have hUr : U*U.conjTranspose=1 := by
    dsimp only [U]
    rw [← frame_adjoint, ← D.conjugate_mul, G.right_unitary, D.conjugate_one]
  have hent : ¬ IsProductPreserving U := fun h => hg ((CompactRecovery.productPreserving_conjugate_iff D _).mp h)
  obtain ⟨c,hc,hrealU⟩ := hNative g
  have haxis := local_axes_of_unary (n := G.arity g) _ _ h1 (fun p _ h => framed_lift_any D p h)
  obtain ⟨i,hi⟩ := exists_nonlocal_conjugate U hUl hUr hent
  rcases hi with hx | hz
  · apply framed_real_three_of_nonlocal_any D h1 (U*atSite i localX*U.conjTranspose)
      (framed_native_conjugate_generator D g (haxis i localX (Or.inl rfl)))
    · exact projectively_real_conjugate U _ c hc hrealU (real_atSite_entries i localX (Or.inl rfl))
    · exact hx
  · apply framed_real_three_of_nonlocal_any D h1 (U*atSite i z*U.conjTranspose)
      (framed_native_conjugate_generator D g (haxis i z (Or.inr (Or.inl rfl))))
    · exact projectively_real_conjugate U _ c hc hrealU (real_atSite_entries i z (Or.inr (Or.inl rfl)))
    · exact hz

end AmplitudeNorm.ThreeWireControlRecovery
