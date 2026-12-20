import AmplitudeNorm.CoherentRealFrameRecoveryCircle
import AmplitudeNorm.CoherentRealFrameRecoveryGeneric
import AmplitudeNorm.CoherentControlRecoveryPhysicalGrid

/-! Literal native gate application and computational unary pinning in the
single semantic diagonal frame selected by the preparable real circle. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentControl CoherentControlRecovery
open scoped BigOperators

/-- One physical output port, not a new gate. -/
def singlePort {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

theorem fill_singlePort {n : ℕ} (i : Fin n) (x : Bits n) (b : Bits 1) :
    fillPorts (singlePort i) x b=Function.update x i (b 0) := by
  classical
  ext j
  by_cases hj : j=i
  · subst j
    rw [Function.update_self]
    exact fillPorts_on_port (singlePort i) x b 0
  · rw [fillPorts_off_port,Function.update_of_ne hj]
    rintro ⟨k,hk⟩
    exact hj hk.symm

/-- Keep one output of an actual preparation and pin the others computationally. -/
def pinState {G : Library} {n : ℕ} (T : Gadget G 0 n) (x : Bits n) (i : Fin n) : Gadget G 0 1 where
  width := T.width
  circuit := T.circuit
  inputPorts := T.inputPorts
  outputPorts := (singlePort i).trans T.outputPorts
  initialBits := T.initialBits
  finalBits := fillPorts T.outputPorts T.finalBits x

theorem pinState_matrix {G : Library} {n : ℕ} (T : Gadget G 0 n) (x : Bits n) (i : Fin n)
    (b : Bits 1) (z : Bits 0) :
    (pinState T x i).matrix b z=T.matrix (Function.update x i (b 0)) z := by
  unfold pinState Gadget.matrix
  rw [GadgetComposition.fill_nested,fill_singlePort]

/-- The same pinning operation extends from literal preparations to their closure. -/
theorem unary_slice_available {G : Library} {n : ℕ}
    (M : Matrix (Bits n) (Bits 0) ℂ) (hM : M∈rectangularClosure G 0 n)
    (x : Bits n) (i : Fin n) :
    (fun (b : Bits 1) (z : Bits 0) => M (Function.update x i (b 0)) z) ∈
      rectangularClosure G 0 1 := by
  have hc : Continuous (fun M : Matrix (Bits n) (Bits 0) ℂ =>
      fun (b : Bits 1) (z : Bits 0) => M (Function.update x i (b 0)) z) := by fun_prop
  have hh := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hM)
  apply closure_mono ?_ hh
  rintro _ ⟨_,⟨T,c,hc,rfl⟩,rfl⟩
  exact ⟨pinState T x i,c,hc,by ext b z; simp [pinState_matrix]⟩

theorem tensorEntry_update (D : DiagonalUnaryFrame) {n : ℕ} (x : Bits n) (i : Fin n) (b : Bool) :
    D.tensorEntry (Function.update x i b)=D.entry b*∏ j ∈ Finset.univ.erase i, D.entry (x j) := by
  classical
  have he : (fun j => D.entry (Function.update x i b j))=
      Function.update (fun j => D.entry (x j)) i (D.entry b) := by
    ext j
    by_cases hj : j=i <;> simp [hj]
  rw [DiagonalUnaryFrame.tensorEntry,he,Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]

/-- Scalar-saturated unary preparability is exactly one real circle in D. -/
def UnaryRealCircle (G : Library) (D : DiagonalUnaryFrame) : Prop :=
  ∀ v : UnaryState, v∈rectangularClosure G 0 1 ↔
    ProjectivelyRealVector (fun b : Bool => star (D.entry b)*v (fun _ => b) Fin.elim0)

/-- All framed real product inputs are genuine preparation limits. -/
theorem framed_product_available {G : Library} (D : DiagonalUnaryFrame)
    (hcircle : UnaryRealCircle G D) {n : ℕ} (f : Fin n → Bool → ℝ) :
    (fun (x : Bits n) (_ : Bits 0) => ∏ i, D.entry (x i)*(f i (x i) : ℂ)) ∈
      rectangularClosure G 0 n := by
  have hv (i : Fin n) : (fun (x : Bits 1) (_ : Bits 0) =>
      D.entry (x 0)*(f i (x 0) : ℂ)) ∈ rectangularClosure G 0 1 := by
    apply (hcircle _).mpr
    refine ⟨1,one_ne_zero,?_⟩
    intro b
    have he : star (D.entry b)*D.entry b=1 := by
      rw [Complex.star_def,Complex.conj_mul',D.unit_modulus]; norm_num
    simp only [one_mul,← mul_assoc,he]
    simp
  exact productClosureState_available _ hv

/-- Native application retains the original actual gate and all computational
pins. Reality of each unary slice is supplied solely by the preparable circle. -/
theorem native_framed_unary_slices {G : Library} (D : DiagonalUnaryFrame)
    (hcircle : UnaryRealCircle G D) (g : Fin G.gateCount)
    (f : Fin (G.arity g) → Bool → ℝ) (x : Bits (G.arity g)) (i : Fin (G.arity g)) :
    ProjectivelyRealVector (fun b : Bool =>
      (D.conjugate (G.matrix g)).mulVec (fun y => ∏ j, (f j (y j) : ℂ)) (Function.update x i b)) := by
  classical
  let input : Matrix (Bits (G.arity g)) (Bits 0) ℂ :=
    fun y _ => ∏ j, D.entry (y j)*(f j (y j) : ℂ)
  have hinput : input∈rectangularClosure G 0 (G.arity g) := framed_product_available D hcircle f
  have hgate : G.matrix g∈rectangularClosure G (G.arity g) (G.arity g) := by
    have hh := rectangular_actual_mem (FilteredCircuitProbabilities.circuitGadget (PhysicalOddExistence.nativeCircuit G g))
    simpa [FilteredCircuitProbabilities.circuitGadget_matrix,PhysicalOddExistence.nativeCircuit_eval] using hh
  have hpin := unary_slice_available _ (rectangular_mul hgate hinput) x i
  have hr := (hcircle _).mp hpin
  let c : ℂ := star (∏ j ∈ Finset.univ.erase i, D.entry (x j))
  have hc : c ≠ 0 := by
    apply star_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact norm_ne_zero_iff.mp (by rw [D.unit_modulus]; norm_num)
  have he (y : Bits (G.arity g)) :
      (D.conjugate (G.matrix g)).mulVec (fun y => ∏ j, (f j (y j) : ℂ)) y =
      star (D.tensorEntry y)*(G.matrix g*input) y Fin.elim0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec,dotProduct,DiagonalUnaryFrame.conjugate,
      input,DiagonalUnaryFrame.tensorEntry,Finset.prod_mul_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _; ring
  have hsame : (fun b : Bool =>
      (D.conjugate (G.matrix g)).mulVec (fun y => ∏ j, (f j (y j) : ℂ)) (Function.update x i b))=
      c • (fun b : Bool => star (D.entry b)*(G.matrix g*input) (Function.update x i b) Fin.elim0) := by
    ext b
    rw [he,tensorEntry_update]
    simp [c,star_mul,mul_assoc,mul_comm,mul_left_comm]
  rw [hsame]
  apply (projectivelyRealVector_smul_iff _ hc).mpr
  exact hr

/-- Exact unary-circle equality implies native reality in that same semantic
frame. Generic product inputs and computational pins have been constructed,
not postulated, and exceptional zero outputs were removed by polynomial limits. -/
theorem nativeProjectivelyReal_of_unaryRealCircle {G : Library}
    (D : DiagonalUnaryFrame) (hcircle : UnaryRealCircle G D) :
    FullSixWireControlRecovery.NativeProjectivelyReal D G := by
  intro g
  apply projectively_real_of_full_support_slices _ ?_ (fun f _ x i =>
    native_framed_unary_slices D hcircle g f x i)
  rw [D.conjugate_eq]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = (D.tensorMatrix (G.arity g)).conjTranspose * (G.matrix g *
      (D.tensorMatrix (G.arity g)*(D.tensorMatrix (G.arity g)).conjTranspose) *
      (G.matrix g).conjTranspose) * D.tensorMatrix (G.arity g) := by simp only [mul_assoc]
    _ = 1 := by simp [G.right_unitary]

/-- The genuine unary preparation circle, expressed in an arbitrary unitary
coordinate system, determines an algebraic diagonal common native real frame. -/
theorem algebraic_native_real_frame_of_semantic_circle {G : Library}
    (hcoh : G.HasForwardCoherence) (U : Matrix Bool Bool ℂ)
    (hU : U.conjTranspose*U=1)
    (hcircle : ∀ v : UnaryState, v∈rectangularClosure G 0 1 ↔
      ProjectivelyRealVector (U.mulVec (fun b => v (fun _ => b) Fin.elim0))) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      UnaryRealCircle G D ∧ FullSixWireControlRecovery.NativeProjectivelyReal D G := by
  obtain ⟨T,h0,h1⟩ := hcoh
  let a : Bool → ℂ := fun b => T.matrix (fun _ => b) Fin.elim0
  have ha : ∀ b, a b ≠ 0 := by intro b; cases b <;> assumption
  have hseed := (hcircle T.matrix).mp (rectangular_actual_mem T)
  have hcomp (j : Bool) : ProjectivelyRealVector (fun i => U i j) := by
    have hh := (hcircle (computationalUnaryState j)).mp (computationalUnaryState_available G j)
    have he : (fun b => computationalUnaryState j (fun _ => b) Fin.elim0)=Pi.single j (1 : ℂ) := by
      ext b
      simp [computationalUnaryState,Pi.single_apply]
    rw [he,Matrix.mulVec_single_one] at hh
    exact hh
  obtain ⟨D,hD,he⟩ := algebraic_diagonal_circle_identification U hU a ha
    (fun b => T.matrix_isAlgebraic _ _) hcomp hseed
  have hDcircle : UnaryRealCircle G D := by
    intro v
    exact (hcircle v).trans (he _)
  exact ⟨D,hD,hDcircle,nativeProjectivelyReal_of_unaryRealCircle D hDcircle⟩

end AmplitudeNorm.CoherentRealFrameRecovery
