import AmplitudeNorm.CoherentControlClosure

/-! Directed reduced transitions used in the infinite-orthogonal-ray argument.
Every transition is a compiled acyclic preparation/effect network. The trace
notation below is only a proven finite coefficient identity. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary CircuitTensor LiveWireNetwork
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Prepare S beside the data input and consume the matching other outputs
against T, retaining the final output of S. -/
def transitionGadget {G : Library} {n : ℕ}
    (S T : Gadget (DaggerLibrary.library G) 0 (n+1)) :
    Gadget (DaggerLibrary.library G) 1 1 :=
  GadgetComposition.compose
    (GadgetTensor.tensor S (GadgetNetwork.identity _ 1))
    (reindex (GadgetTensor.tensor (DaggerLibrary.daggerGadget T) (GadgetNetwork.identity _ 1))
      (swapLast n) (Equiv.refl _))

def transitionMatrix {n : ℕ} (s t : Matrix (Bits (n+1)) (Bits 0) ℂ) : QMatrix 1 :=
  fun y x => ∑ z : Bits n, s (join z y) Fin.elim0 * star (t (join z x) Fin.elim0)

/-- Exact physical realization of the independently defined transition matrix. -/
theorem transitionGadget_matrix {G : Library} {n : ℕ}
    (S T : Gadget (DaggerLibrary.library G) 0 (n+1)) :
    (transitionGadget S T).matrix = transitionMatrix S.matrix T.matrix := by
  classical
  rw [transitionGadget, GadgetComposition.compose_matrix]
  ext y x
  rw [Matrix.mul_apply, sum_bits_join]
  simp_rw [sum_bits_join (n := n) (m := 1)]
  simp only [reindex_matrix, Equiv.coe_refl, Function.comp_id, swapLast_join,
    tensor_state_identity, tensor_effect_identity, DaggerLibrary.daggerGadget_matrix,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [transitionMatrix]
  apply Finset.sum_congr rfl
  intro z hz
  simp [mul_comm]

/-- Trace is the ordinary inner product of the two prepared states. -/
theorem transition_trace {n : ℕ} (s t : Matrix (Bits (n+1)) (Bits 0) ℂ) :
    (transitionMatrix s t).trace = ∑ y, star (t y Fin.elim0) * s y Fin.elim0 := by
  rw [sum_bits_join]
  simp only [Matrix.trace, Matrix.diag_apply, transitionMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro y hy
  ring

theorem transition_adjoint {n : ℕ} (s t : Matrix (Bits (n+1)) (Bits 0) ℂ) :
    (transitionMatrix s t).conjTranspose = transitionMatrix t s := by
  ext y x
  simp only [Matrix.conjTranspose_apply, transitionMatrix, star_sum, star_mul, star_star, mul_comm]

theorem transition_smul {n : ℕ} (s t : Matrix (Bits (n+1)) (Bits 0) ℂ) (c d : ℂ) :
    transitionMatrix (c • s) (d • t) = (c * star d) • transitionMatrix s t := by
  ext y x
  simp only [transitionMatrix, Matrix.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- The directed transition remains available for independently limiting
preparable rays. No exact orthogonal approximants are required. -/
theorem transition_available {G : Library} {n : ℕ}
    {s t : Matrix (Bits (n+1)) (Bits 0) ℂ}
    (hs : s ∈ rectangularClosure G 0 (n+1)) (ht : t ∈ rectangularClosure G 0 (n+1)) :
    transitionMatrix s t ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hactual {u v : Matrix (Bits (n+1)) (Bits 0) ℂ}
      (hu : u ∈ rectangularActual G 0 (n+1)) (hv : v ∈ rectangularActual G 0 (n+1)) :
      transitionMatrix u v ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    obtain ⟨S, c, hc, rfl⟩ := hu
    obtain ⟨T, d, hd, rfl⟩ := hv
    rw [transition_smul]
    apply physicalClosure_smul ?_ _ (mul_ne_zero hc (star_ne_zero.mpr hd))
    have h := PhysicalFlowClosure.dagger_gadget_mem
      (transitionGadget (DaggerLibrary.embedGadget S) (DaggerLibrary.embedGadget T))
    simpa only [transitionGadget_matrix, DaggerLibrary.embedGadget_matrix] using h
  have hfixed (u : Matrix (Bits (n+1)) (Bits 0) ℂ) (hu : u ∈ rectangularActual G 0 (n+1)) :
      transitionMatrix u t ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    have hcont : Continuous (fun v : Matrix (Bits (n+1)) (Bits 0) ℂ => transitionMatrix u v) := by
      unfold transitionMatrix
      fun_prop
    have h := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ ht)
    exact (closure_minimal (by rintro _ ⟨v, hv, rfl⟩; exact hactual hu hv) isClosed_closure) h
  have hcont : Continuous (fun u : Matrix (Bits (n+1)) (Bits 0) ℂ => transitionMatrix u t) := by
    unfold transitionMatrix
    fun_prop
  have h := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hs)
  exact (closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact hfixed u hu) isClosed_closure) h

/-- The two-dimensional Cayley--Hamilton identity in tracefree form. -/
theorem tracefree_square (M : QMatrix 1) (ht : M.trace = 0) :
    M * M = (-M.det) • 1 := by
  have ht' : M (fun _ => true) (fun _ => true) = -M (fun _ => false) (fun _ => false) := by
    have h : M (fun _ => false) (fun _ => false) + M (fun _ => true) (fun _ => true) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, unary_sum] using ht
    linear_combination h
  ext y x
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
  rw [hy, hx, Matrix.mul_apply, unary_sum, unary_det]
  cases y 0 <;> cases x 0 <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ht',
      show (fun _ : Fin 1 => false) ≠ (fun _ => true) from by decide,
      show (fun _ : Fin 1 => true) ≠ (fun _ => false) from by decide,
      ite_true, ite_false, mul_one, mul_zero] <;> ring

/-- Every nonsingular tracefree available unary is reversibly available
projectively, by a scalar multiple of the same physical letter. -/
theorem tracefree_inverse_available {G : Library} (M : QMatrix 1)
    (hM : M ∈ PhysicalFlowClosure.physicalClosure G 1) (ht : M.trace = 0) (hd : M.det ≠ 0) :
    M⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hn : -M.det ≠ 0 := neg_ne_zero.mpr hd
  have hi : ((-M.det)⁻¹ • M) * M = 1 := by
    rw [Matrix.smul_mul, tracefree_square M ht, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [Matrix.inv_eq_left_inv hi]
  exact physicalClosure_smul hM _ (inv_ne_zero hn)

/-- Computational pinning of an available square map, retaining its scalar. -/
def unaryColumn (M : QMatrix 1) (b : Bool) : UnaryState := fun y _ => M y (fun _ => b)

theorem unaryColumn_available {G : Library} (M : QMatrix 1)
    (hM : M ∈ PhysicalFlowClosure.physicalClosure G 1) (b : Bool) :
    unaryColumn M b ∈ rectangularClosure G 0 1 := by
  have h := rectangular_mul hM (rectangular_actual_mem (LiveWireNetwork.prepare G (fun _ => b)))
  have he : M * (LiveWireNetwork.prepare G (fun _ => b)).matrix = unaryColumn M b := by
    ext y z
    simp [Matrix.mul_apply, LiveWireNetwork.prepare_matrix, unaryColumn]
  rwa [he] at h

/-- Tracefree transitions pair a computational column with the opposite
adjoint column to produce orthogonal rays, even for singular transitions. -/
theorem tracefree_column_orthogonal (M : QMatrix 1) (ht : M.trace = 0) (b : Bool) :
    ∑ y, star (unaryColumn M b y Fin.elim0) *
      unaryColumn M.conjTranspose (!b) y Fin.elim0 = 0 := by
  have h := congrArg (fun A : QMatrix 1 => A (fun _ => !b) (fun _ => b)) (tracefree_square M ht)
  have hneq : (fun _ : Fin 1 => !b) ≠ (fun _ => b) := by
    intro he
    have hb := congrFun he 0
    cases b <;> simp_all
  have hz : ∑ y, M (fun _ => !b) y * M y (fun _ => b) = 0 := by
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hneq, mul_zero] using h
  have hs := congrArg star hz
  simpa only [unaryColumn, Matrix.conjTranspose_apply, star_sum, star_mul, star_zero, mul_comm] using hs

/-- A coherent orthogonal pair in genuine forward projective closure. -/
def HasClosedCoherentOrthogonalPair (G : Library) : Prop :=
  ∃ v w : UnaryState,
    v ∈ rectangularClosure G 0 1 ∧ w ∈ rectangularClosure G 0 1 ∧
    (coordinates v).1 ≠ 0 ∧ (coordinates v).2 ≠ 0 ∧
    (coordinates w).1 ≠ 0 ∧ (coordinates w).2 ≠ 0 ∧
    ∑ y, star (v y Fin.elim0) * w y Fin.elim0 = 0

/-- Any coherent column of an available tracefree map already gives a coherent
orthogonal pair. This is a physical consequence, not an assumed complement rule. -/
theorem tracefree_coherent_column_gives_pair {G : Library} (M : QMatrix 1)
    (hM : M ∈ PhysicalFlowClosure.physicalClosure G 1) (ht : M.trace = 0) (b : Bool)
    (h₀ : M (fun _ => false) (fun _ => b) ≠ 0)
    (h₁ : M (fun _ => true) (fun _ => b) ≠ 0) : HasClosedCoherentOrthogonalPair G := by
  let v := unaryColumn M b
  let w := unaryColumn M.conjTranspose (!b)
  have hv₀ : (coordinates v).1 ≠ 0 := h₀
  have hv₁ : (coordinates v).2 ≠ 0 := h₁
  have hwn : ProjectiveGrid.NonzeroRay (coordinates w) := by
    cases b
    · exact Or.inl (star_ne_zero.mpr h₁)
    · exact Or.inr (star_ne_zero.mpr h₀)
  have ho : ∑ y, star (v y Fin.elim0) * w y Fin.elim0 = 0 := tracefree_column_orthogonal M ht b
  have horth : star (coordinates v).1 * (coordinates w).1 +
      star (coordinates v).2 * (coordinates w).2 = 0 := by
    simpa only [coordinates, unary_sum] using ho
  obtain ⟨hw₀, hw₁⟩ := coherent_orthogonal_coherent (coordinates v) (coordinates w) hv₀ hv₁ hwn horth
  exact ⟨v, w, unaryColumn_available M hM b,
    unaryColumn_available M.conjTranspose (rectangular_adjoint hM) (!b), hv₀, hv₁, hw₀, hw₁, ho⟩

/-- If computational rays are the only orthogonal pair, every available
tracefree unary obeys exactly the two polynomial constraints used in the paper. -/
theorem no_coherent_pair_tracefree_constraints {G : Library}
    (hG : ¬ HasClosedCoherentOrthogonalPair G) (M : QMatrix 1)
    (hM : M ∈ PhysicalFlowClosure.physicalClosure G 1) (ht : M.trace = 0) :
    M (fun _ => false) (fun _ => false) * M (fun _ => false) (fun _ => true) = 0 ∧
    M (fun _ => false) (fun _ => false) * M (fun _ => true) (fun _ => false) = 0 := by
  have hd : M (fun _ => true) (fun _ => true) = -M (fun _ => false) (fun _ => false) := by
    have h : M (fun _ => false) (fun _ => false) + M (fun _ => true) (fun _ => true) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, unary_sum] using ht
    linear_combination h
  constructor
  · by_contra h
    have ha := (mul_ne_zero_iff.mp h).1
    have hb := (mul_ne_zero_iff.mp h).2
    apply hG
    apply tracefree_coherent_column_gives_pair M hM ht true hb
    rw [hd]
    exact neg_ne_zero.mpr ha
  · by_contra h
    exact hG (tracefree_coherent_column_gives_pair M hM ht false
      (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2)

end AmplitudeNorm.CoherentControl
