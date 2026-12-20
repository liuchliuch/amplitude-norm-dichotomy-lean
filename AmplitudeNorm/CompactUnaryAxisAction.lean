import AmplitudeNorm.CompactUnaryOneAxis
import AmplitudeNorm.CompactUnaryAction
import AmplitudeNorm.TensorFactorBalance

/-! Actual invertible unary gadgets act projectively by unitary matrices.
Their actual adjoints provide the inverse on available rays, so any supporting
axis transports to another supporting axis. A moved axis forces an octahedron. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open Matrix CompactGHZ

def finUnary (M : QMatrix 1) : QubitMatrix := M.submatrix unaryFin unaryFin

@[simp] theorem finUnary_conjTranspose (M : QMatrix 1) :
    finUnary M.conjTranspose = (finUnary M).conjTranspose := by
  exact (Matrix.conjTranspose_submatrix M unaryFin unaryFin).symm

@[simp] theorem finUnary_smul (z : ℂ) (M : QMatrix 1) : finUnary (z • M) = z • finUnary M := rfl

@[simp] theorem finUnary_mul (M N : QMatrix 1) : finUnary (M*N) = finUnary M * finUnary N := by
  exact (Matrix.submatrix_mul_equiv M N unaryFin unaryFin unaryFin).symm

@[simp] theorem finUnary_one : finUnary 1 = 1 := Matrix.submatrix_one_equiv unaryFin

/-- Positive scalar normalization is a mathematical matrix coordinate only. -/
theorem exists_normalized_actualUnary {G : Library} (hG : ¬ G.HasUnaryFilter)
    (T : Gadget (DaggerLibrary.library G) 1 1) (hd : T.matrix.det ≠ 0) :
    ∃ (t : ℂ) (N : QubitMatrix), t ≠ 0 ∧ IsUnitary N ∧ N = t • finUnary T.matrix := by
  obtain ⟨c,hc,hl,hr⟩ := scalarUnitary_right_gram T.matrix (dagger_scalarUnitary hG T hd)
  have hfl : (finUnary T.matrix).conjTranspose * finUnary T.matrix = (c : ℂ) • 1 := by
    have h := congrArg finUnary hl
    simpa only [finUnary_mul,finUnary_conjTranspose,finUnary_smul,finUnary_one] using h
  have hfr : finUnary T.matrix * (finUnary T.matrix).conjTranspose = (c : ℂ) • 1 := by
    have h := congrArg finUnary hr
    simpa only [finUnary_mul,finUnary_conjTranspose,finUnary_smul,finUnary_one] using h
  refine ⟨(Real.sqrt c : ℂ)⁻¹,(Real.sqrt c : ℂ)⁻¹ • finUnary T.matrix,?_,?_,rfl⟩
  · apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  · exact TensorFactorBalance.normalize_grams _ c hc hfl hfr

/-- Mathematical nonzero scalar multiples of actual preparation vectors. -/
def AvailableVector (G : Library) (v : Fin 2 → ℂ) : Prop :=
  ∃ R : Gadget G 0 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • actualUnaryVector R

theorem actual_availableVector {G : Library} (R : Gadget G 0 1) :
    AvailableVector G (actualUnaryVector R) := ⟨R,1,one_ne_zero,by simp⟩

theorem actualUnaryVector_compose {G : Library} (R : Gadget G 0 1) (T : Gadget G 1 1) :
    actualUnaryVector (GadgetComposition.compose R T) =
      (finUnary T.matrix).mulVec (actualUnaryVector R) := by
  ext i
  rw [actualUnaryVector,GadgetComposition.compose_matrix,Matrix.mul_apply,← unaryFin.sum_comp]
  rfl

/-- Scalar-coordinate representatives of actual unary gadgets preserve
available vectors via literal forward composition. -/
theorem availableVector_mul {G : Library} (T : Gadget G 1 1)
    (N : QubitMatrix) (t : ℂ) (ht : t ≠ 0) (he : N = t • finUnary T.matrix)
    (v : Fin 2 → ℂ) (hv : AvailableVector G v) : AvailableVector G (N.mulVec v) := by
  obtain ⟨R,c,hc,rfl⟩ := hv
  refine ⟨GadgetComposition.compose R T,t*c,mul_ne_zero ht hc,?_⟩
  rw [actualUnaryVector_compose,he,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]

/-- The actual adjoint preserves the same ray set; normalization introduces
only a conjugated nonzero mathematical scalar. -/
theorem availableVector_adjoint {G : Library} (T : Gadget (DaggerLibrary.library G) 1 1)
    (N : QubitMatrix) (t : ℂ) (ht : t ≠ 0) (he : N = t • finUnary T.matrix)
    (v : Fin 2 → ℂ) (hv : AvailableVector (DaggerLibrary.library G) v) :
    AvailableVector (DaggerLibrary.library G) (N.conjTranspose.mulVec v) := by
  apply availableVector_mul (DaggerLibrary.daggerGadget T) N.conjTranspose (star t) (star_ne_zero.mpr ht) ?_ v hv
  rw [he,Matrix.conjTranspose_smul,DaggerLibrary.daggerGadget_matrix,finUnary_conjTranspose]

/-- A statement about actual nonzero Bloch rays extends to their nonzero
scalar-coordinate representatives. -/
theorem availableVector_axis {G : Library} (n : BlochVector)
    (haxis : ∀ R : Gadget G 0 1, R.matrix ≠ 0 → InAxisEquator n (bloch (rayCoordinates R)))
    (v : Fin 2 → ℂ) (hv : AvailableVector G v) (hvn : v ≠ 0) :
    InAxisEquator n (bloch (vectorRay v)) := by
  obtain ⟨R,c,hc,he⟩ := hv
  have hR : R.matrix ≠ 0 := by
    intro hz
    apply hvn
    rw [he]
    ext i
    simp [actualUnaryVector,hz]
  have hbloch : bloch (vectorRay v) = bloch (rayCoordinates R) := by
    apply bloch_eq_of_same_ray _ _ ((vectorRay_nonzero_iff v).mpr hvn) ((state_ne_zero_iff R).mp hR)
    rw [he]
    change (c * actualUnaryVector R 0) * actualUnaryVector R 1 =
      actualUnaryVector R 0 * (c * actualUnaryVector R 1)
    ring
  rw [hbloch]
  exact haxis R hR

/-- Every normalized invertible actual unary transports a supporting axis
to another supporting axis. Its actual adjoint supplies every preimage. -/
theorem actual_unary_transports_axis {G : Library}
    (a : Fin 2 → ℂ) (ha : a ≠ 0)
    (haxis : ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
      InAxisEquator (bloch (vectorRay a)) (bloch (rayCoordinates R)))
    (T : Gadget (DaggerLibrary.library G) 1 1)
    (N : QubitMatrix) (hN : IsUnitary N) (t : ℂ) (ht : t ≠ 0) (he : N = t • finUnary T.matrix) :
    ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
      InAxisEquator (bloch (vectorRay (N.mulVec a))) (bloch (rayCoordinates R)) := by
  intro R hR
  have hv : actualUnaryVector R ≠ 0 :=
    (vectorRay_nonzero_iff _).mp ((state_ne_zero_iff R).mp hR)
  have hNd : IsUnitary N.conjTranspose := by
    simpa only [IsUnitary,Matrix.conjTranspose_conjTranspose] using And.symm hN
  have hp := availableVector_adjoint T N t ht he (actualUnaryVector R) (actual_availableVector R)
  have hpn := unitary_mulVec_nonzero N.conjTranspose hNd _ hv
  have hpre := availableVector_axis _ haxis _ hp hpn
  have hout := unitary_bloch_axisEquator N hN a (N.conjTranspose.mulVec (actualUnaryVector R)) ha hpn hpre
  have hc : N.mulVec (N.conjTranspose.mulVec (actualUnaryVector R)) = actualUnaryVector R := by
    rw [Matrix.mulVec_mulVec,hN.2,Matrix.one_mulVec]
  rw [hc] at hout
  exact hout

/-- Literal six-point containment, not a new physical operation. -/
def HasBlochOctahedron (G : Library) : Prop :=
  ∃ n m : BlochVector, UnitBloch n ∧ UnitBloch m ∧ n ⬝ᵥ m = 0 ∧
    ∀ R : Gadget G 0 1, R.matrix ≠ 0 → InAxisOctahedron n m (bloch (rayCoordinates R))

/-- If one actual invertible unary moves a supporting unoriented axis,
the available ray set is already octahedral. -/
theorem octahedron_of_axis_moved {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (a : Fin 2 → ℂ) (ha : a ≠ 0)
    (haxis : ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
      InAxisEquator (bloch (vectorRay a)) (bloch (rayCoordinates R)))
    (T : Gadget (DaggerLibrary.library G) 1 1)
    (N : QubitMatrix) (hN : IsUnitary N) (t : ℂ) (ht : t ≠ 0) (he : N = t • finUnary T.matrix)
    (hmoved : bloch (vectorRay (N.mulVec a)) ≠ bloch (vectorRay a))
    (hmoved' : bloch (vectorRay (N.mulVec a)) ≠ -bloch (vectorRay a)) :
    HasBlochOctahedron (DaggerLibrary.library G) := by
  have hnew := actual_unary_transports_axis a ha haxis T N hN t ht he
  have hn := bloch_unit _ ((vectorRay_nonzero_iff a).mpr ha)
  have hm := bloch_unit _ ((vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero N hN a ha))
  obtain ⟨F,hFn,hFd⟩ := exists_four_actual_rays hG hcoh
  let B : Fin 3 → BlochVector := fun i => bloch (rayCoordinates (F i.castSucc))
  have hBi : Function.Injective B := by
    intro i j hij
    by_contra hne
    have hne' : i.castSucc ≠ j.castSucc := fun h => hne (Fin.castSucc_inj.mp h)
    exact distinctRays_bloch_ne _ _ (hFn _) (hFn _) (hFd hne') hij
  have hBa : ∀ i, InAxisEquator (bloch (vectorRay a)) (B i) ∧
      InAxisEquator (bloch (vectorRay (N.mulVec a))) (B i) := by
    intro i
    have hR := (state_ne_zero_iff (F i.castSucc)).mpr (hFn _)
    exact ⟨haxis _ hR,hnew _ hR⟩
  have hperp := distinct_axis_intersection_forces_perpendicular hn hm hmoved hmoved' B hBi hBa
  refine ⟨_,_,hn,hm,hperp,?_⟩
  intro R hR
  exact perpendicular_intersection_octahedron hn hm hperp (haxis R hR) (hnew R hR)

/-- The remaining branch of compact rigidity is exact axis preservation by
all normalized actual invertible unaries. A moved axis has already closed. -/
theorem octahedron_or_axis_fixed {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    HasBlochOctahedron (DaggerLibrary.library G) ∨
    ∃ a : Fin 2 → ℂ, a ≠ 0 ∧
      (∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
        InAxisEquator (bloch (vectorRay a)) (bloch (rayCoordinates R))) ∧
      ∀ T : Gadget (DaggerLibrary.library G) 1 1, T.matrix.det ≠ 0 →
        ∀ N : QubitMatrix, IsUnitary N → ∀ t : ℂ, t ≠ 0 → N = t • finUnary T.matrix →
          bloch (vectorRay (N.mulVec a)) = bloch (vectorRay a) ∨
          bloch (vectorRay (N.mulVec a)) = -bloch (vectorRay a) := by
  obtain ⟨n,hn,haxis⟩ := exists_actual_one_axis hG hcoh g hg
  obtain ⟨v,hv,hvn⟩ := exists_ray_of_unitBloch n hn
  let a : Fin 2 → ℂ := ![v.1,v.2]
  have ha : a ≠ 0 := (vectorRay_nonzero_iff a).mp hv
  have haxis' : ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
      InAxisEquator (bloch (vectorRay a)) (bloch (rayCoordinates R)) := by
    intro R hR
    change InAxisEquator (bloch v) (bloch (rayCoordinates R))
    rw [hvn]
    exact haxis R hR
  by_cases ho : HasBlochOctahedron (DaggerLibrary.library G)
  · exact Or.inl ho
  · refine Or.inr ⟨a,ha,haxis',?_⟩
    intro T _ N hN t ht he
    by_contra! hm
    exact ho (octahedron_of_axis_moved hG hcoh a ha haxis' T N hN t ht he hm.1 hm.2)

end AmplitudeNorm.CompactUnary
