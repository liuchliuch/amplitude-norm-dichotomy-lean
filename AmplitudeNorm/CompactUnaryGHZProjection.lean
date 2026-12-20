import AmplitudeNorm.CompactGHZActualState
import AmplitudeNorm.CompactUnaryBloch

/-! Projection of an actual GHZ resource onto any available unary ray.
Local unitaries are only mathematical coordinates; the projection itself is
an actual adjoint effect composed with the actual three-output state. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open CircuitTensor CompactGHZ

def projectTensor (v : Fin 2 → ℂ) (s : ThreeTensor) : QubitMatrix :=
  fun j k => ∑ i, s i j k * star (v i)

theorem projectTensor_actFirst (U : QubitMatrix) (hU : IsUnitary U)
    (v : Fin 2 → ℂ) (s : ThreeTensor) :
    projectTensor (U.mulVec v) (actFirst U s) = projectTensor v s := by
  ext j k
  exact unitary_contraction U hU (fun i => s i j k) v

theorem projectTensor_actSecond (V : QubitMatrix) (v : Fin 2 → ℂ) (s : ThreeTensor) :
    projectTensor v (actSecond V s) = V * projectTensor v s := by
  ext j k
  simp [projectTensor,actSecond,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem projectTensor_actThird (W : QubitMatrix) (v : Fin 2 → ℂ) (s : ThreeTensor) :
    projectTensor v (actThird W s) = projectTensor v s * W.transpose := by
  ext j k
  simp [projectTensor,actThird,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem projectTensor_localTransform (U V W : QubitMatrix) (hU : IsUnitary U)
    (v : Fin 2 → ℂ) (s : ThreeTensor) :
    projectTensor (U.mulVec v) (localTransform U V W s) =
      V * projectTensor v s * W.transpose := by
  rw [localTransform,projectTensor_actThird,projectTensor_actSecond,projectTensor_actFirst U hU]

theorem projectTensor_scaled_ghz (v : Fin 2 → ℂ) (r : ℂ) :
    projectTensor v (scaleTensor r ghz) =
      (r / (Real.sqrt 2 : ℂ)) • Matrix.diagonal (fun i => star (v i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projectTensor,scaleTensor,ghz,normalForm,Fin.sum_univ_two,Matrix.diagonal,
      div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

def actualUnaryVector {G : Library} (R : Gadget G 0 1) : Fin 2 → ℂ :=
  fun i => R.matrix (unaryFin i) Fin.elim0

def actualPairMatrix {G : Library} (B : Gadget G 0 2) : QubitMatrix :=
  fun i j => B.matrix (retainedBits (finTwoEquiv i) (finTwoEquiv j) ∘ finTwoEquiv) Fin.elim0

def projectFirst {G : Library} (S : Gadget (DaggerLibrary.library G) 0 3)
    (R : Gadget (DaggerLibrary.library G) 0 1) : Gadget (DaggerLibrary.library G) 0 2 :=
  GadgetComposition.compose S
    (GadgetTensor.tensor (DaggerLibrary.daggerGadget R) (GadgetNetwork.identity _ 2))

theorem projectFirst_matrix {G : Library} (S : Gadget (DaggerLibrary.library G) 0 3)
    (R : Gadget (DaggerLibrary.library G) 0 1) (b : Bits 2) :
    (projectFirst S R).matrix b Fin.elim0 =
      ∑ a : Bits 1, S.matrix (join a b) Fin.elim0 * star (R.matrix a Fin.elim0) := by
  classical
  rw [projectFirst,GadgetComposition.compose_matrix,Matrix.mul_apply]
  rw [sum_bits_join (n := 1) (m := 2)]
  have ht (a : Bits 1) (y : Bits 2) :
      (GadgetTensor.tensor (DaggerLibrary.daggerGadget R) (GadgetNetwork.identity _ 2)).matrix
        b (join a y) = star (R.matrix a Fin.elim0) * (if b = y then 1 else 0) := by
    have hb : join Fin.elim0 b = b := by ext i; simp [join]
    rw [← hb,GadgetTensor.tensor_matrix_join,DaggerLibrary.daggerGadget_matrix,
      GadgetNetwork.identity_matrix,Matrix.conjTranspose_apply,Matrix.one_apply]
    rw [hb]
  simp only [ht]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single b]
  · simp [mul_comm]
  · intro y hy hyb
    simp [Ne.symm hyb]
  · simp

theorem tripleBits_right_join (a b c : Bool) :
    join (fun _ : Fin 1 => a) (retainedBits b c ∘ finTwoEquiv) = tripleBits a b c := by
  ext i
  fin_cases i <;> rfl

theorem projectFirst_coefficients {G : Library} (S : Gadget (DaggerLibrary.library G) 0 3)
    (R : Gadget (DaggerLibrary.library G) 0 1) :
    actualPairMatrix (projectFirst S R) = projectTensor (actualUnaryVector R) (actualTensor S) := by
  ext i j
  rw [actualPairMatrix,projectFirst_matrix,unary_sum]
  simp only [projectTensor,Fin.sum_univ_two,actualUnaryVector,actualTensor,
    stateTernaryCoefficients,tripleBits_right_join,tripleBits]
  rfl

theorem actualPairMatrix_det {G : Library} (B : Gadget G 0 2) :
    (actualPairMatrix B).det = (marginalFlatten (fun y => B.matrix y Fin.elim0)).det := by
  rw [Matrix.det_fin_two,unary_det]
  unfold actualPairMatrix marginalFlatten
  simp only [join_pair_bits,show finTwoEquiv 0 = false from rfl,
    show finTwoEquiv 1 = true from rfl]
  ring

theorem actualPairMatrix_gram {G : Library} (B : Gadget G 0 2) :
    (actualPairMatrix B).conjTranspose * actualPairMatrix B =
      (marginalMatrix (fun y => B.matrix y Fin.elim0)).transpose.submatrix unaryFin unaryFin := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
    Matrix.transpose_apply,marginalMatrix,unary_sum,Fin.sum_univ_two,actualPairMatrix,
    unaryFin,Equiv.trans_apply,unaryBits,Equiv.coe_fn_mk,join_pair_bits,
    show finTwoEquiv 0 = false from rfl,show finTwoEquiv 1 = true from rfl]
  ring

/-- Every full-rank actual pair has scalar Gram in ordinary Fin2 coordinates. -/
theorem actualPairMatrix_scalarGram {G : Library} (hG : ¬ G.HasUnaryFilter)
    (B : Gadget (DaggerLibrary.library G) 0 2) (hB : (actualPairMatrix B).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (actualPairMatrix B).conjTranspose * actualPairMatrix B = (c : ℂ) • 1 := by
  obtain ⟨c,hc,he⟩ := entangled_pair_maximally_mixed hG B (by rwa [← actualPairMatrix_det])
  refine ⟨c,hc,?_⟩
  rw [actualPairMatrix_gram,he]
  ext i j
  simp [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply,
    unaryFin.injective.eq_iff]

/-- Local mathematical unitaries preserve a scalar Gram, including the
transpose on the second tensor index. -/
theorem scalarGram_local_pair (C V W : QubitMatrix) (hV : IsUnitary V) (hW : IsUnitary W)
    (c : ℂ) (hC : C.conjTranspose * C = c • 1) :
    (V*C*W.transpose).conjTranspose * (V*C*W.transpose) = c • 1 := by
  have hwt : W.transpose.conjTranspose * W.transpose = 1 := by
    have h := congrArg Matrix.transpose hW.2
    simpa only [Matrix.transpose_mul,Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose,Matrix.transpose_one] using h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  calc
    _ = W.transpose.conjTranspose * (C.conjTranspose * (V.conjTranspose * V) * C) * W.transpose := by
      simp only [Matrix.mul_assoc]
    _ = W.transpose.conjTranspose * (c • 1) * W.transpose := by rw [hV.1,Matrix.mul_one,hC]
    _ = c • 1 := by
      rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hwt]

/-- A diagonal GHZ projection is either a pole or has equal amplitude norms
if its untransformed pair is singular or scalar-unitary. -/
theorem diagonal_pair_axis_test (C V W : QubitMatrix) (hV : IsUnitary V) (hW : IsUnitary W)
    (q : ℂ) (hq : q ≠ 0) (v : Fin 2 → ℂ)
    (he : V*C*W.transpose = q • Matrix.diagonal (fun i => star (v i)))
    (hC : C.det = 0 ∨ ∃ c : ℝ, 0 < c ∧ C.conjTranspose * C = (c : ℂ) • 1) :
    v 0 = 0 ∨ v 1 = 0 ∨ Complex.normSq (v 0) = Complex.normSq (v 1) := by
  rcases hC with hC | ⟨c,_,hC⟩
  · have hdet := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_mul,hC,mul_zero,zero_mul] at hdet
    have hp : star (v 0) * star (v 1) = 0 := by
      have hh : q*q*(star (v 0)*star (v 1)) = 0 := by
        simpa [Matrix.det_fin_two,Matrix.smul_apply,Matrix.diagonal,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hdet.symm
      exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hq hq)
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (star_eq_zero.mp h)
    · exact Or.inr (Or.inl (star_eq_zero.mp h))
  · have hgram := scalarGram_local_pair C V W hV hW (c : ℂ) hC
    rw [he] at hgram
    have h0 := congrArg (fun M : QubitMatrix => M 0 0) hgram
    have h1 := congrArg (fun M : QubitMatrix => M 1 1) hgram
    have heq : Complex.normSq q * Complex.normSq (v 0) =
        Complex.normSq q * Complex.normSq (v 1) := by
      have hh := h0.trans h1.symm
      have hre := congrArg Complex.re hh
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal,
        Complex.mul_re,Complex.mul_im] at hre
      simp only [Complex.normSq_apply]
      linear_combination hre
    exact Or.inr (Or.inr (mul_left_cancel₀ (Complex.normSq_pos.mpr hq).ne' heq))


/-- Any available projection of an actual GHZ resource lies on the Schmidt
axis or its equator, in one common mathematical unary frame. -/
theorem actual_ghz_projection_axis_test {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 3) (r : ℂ) (hr : r ≠ 0)
    (U V W : QubitMatrix) (hU : IsUnitary U) (hV : IsUnitary V) (hW : IsUnitary W)
    (hS : localTransform U V W (actualTensor S) = scaleTensor r ghz)
    (R : Gadget (DaggerLibrary.library G) 0 1) :
    (U.mulVec (actualUnaryVector R)) 0 = 0 ∨
    (U.mulVec (actualUnaryVector R)) 1 = 0 ∨
    Complex.normSq ((U.mulVec (actualUnaryVector R)) 0) =
      Complex.normSq ((U.mulVec (actualUnaryVector R)) 1) := by
  have hq : r / (Real.sqrt 2 : ℂ) ≠ 0 := by
    apply div_ne_zero hr
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have he := congrArg (projectTensor (U.mulVec (actualUnaryVector R))) hS
  rw [projectTensor_localTransform U V W hU,projectTensor_scaled_ghz,
    ← projectFirst_coefficients] at he
  apply diagonal_pair_axis_test (actualPairMatrix (projectFirst S R)) V W hV hW
    (r / (Real.sqrt 2 : ℂ)) hq (U.mulVec (actualUnaryVector R)) he
  by_cases hd : (actualPairMatrix (projectFirst S R)).det = 0
  · exact Or.inl hd
  · exact Or.inr (actualPairMatrix_scalarGram hG (projectFirst S R) hd)

/-- Coordinates of an available ray in the mathematical unitary frame U. -/
def framedRay {G : Library} (U : QubitMatrix) (R : Gadget G 0 1) : ℂ × ℂ :=
  ((U.mulVec (actualUnaryVector R)) 0,(U.mulVec (actualUnaryVector R)) 1)

theorem framedRay_nonzero {G : Library} (U : QubitMatrix) (hU : IsUnitary U)
    (R : Gadget G 0 1) (hR : R.matrix ≠ 0) : ProjectiveGrid.NonzeroRay (framedRay U R) := by
  have hv : actualUnaryVector R ≠ 0 := by
    intro hz
    have h := (state_ne_zero_iff R).mp hR
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    exact h.elim (fun hn => hn h0) (fun hn => hn h1)
  by_contra! h
  simp only [ProjectiveGrid.NonzeroRay,framedRay,not_or,not_not] at h
  have hzero : U.mulVec (actualUnaryVector R) = 0 := by
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  apply hv
  calc
    actualUnaryVector R = (1 : QubitMatrix).mulVec (actualUnaryVector R) := (Matrix.one_mulVec _).symm
    _ = (U.conjTranspose * U).mulVec (actualUnaryVector R) := by rw [hU.1]
    _ = U.conjTranspose.mulVec (U.mulVec (actualUnaryVector R)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hzero,Matrix.mulVec_zero]

/-- All actual nonzero rays are in one axis/equator set whenever an actual
GHZ resource exists. This is the large-ray branch of the one-axis proof. -/
theorem actual_ghz_one_axis {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 3) (r : ℂ) (hr : r ≠ 0)
    (U V W : QubitMatrix) (hU : IsUnitary U) (hV : IsUnitary V) (hW : IsUnitary W)
    (hS : localTransform U V W (actualTensor S) = scaleTensor r ghz) :
    ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
      InAxisEquator blochZ (bloch (framedRay U R)) := by
  intro R hR
  apply bloch_axis_or_equator _ (framedRay_nonzero U hU R hR)
  exact actual_ghz_projection_axis_test hG S r hr U V W hU hV hW hS R

/-- Full actual five-ray endpoint: one common unitary coordinate frame
contains every available unary ray in the poles-plus-equator set. -/
theorem exists_one_axis_of_five_rays {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (F : Fin 5 → Gadget (DaggerLibrary.library G) 0 1)
    (hn : ∀ j, ProjectiveGrid.NonzeroRay (rayCoordinates (F j)))
    (hd : Pairwise (fun j k => ProjectiveGrid.DistinctRays (rayCoordinates (F j)) (rayCoordinates (F k))))
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ U : QubitMatrix, IsUnitary U ∧
      ∀ R : Gadget (DaggerLibrary.library G) 0 1, R.matrix ≠ 0 →
        InAxisEquator blochZ (bloch (framedRay U R)) := by
  obtain ⟨S,r,U,V,W,hr,hU,hV,hW,hS⟩ := exists_actual_ghz_resource hG hcoh F hn hd g hg
  exact ⟨U,hU,actual_ghz_one_axis hG S r hr U V W hU hV hW hS⟩

end AmplitudeNorm.CompactUnary
