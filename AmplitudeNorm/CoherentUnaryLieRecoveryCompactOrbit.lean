import AmplitudeNorm.CoherentUnaryLieRecoveryCofinite
import AmplitudeNorm.CoherentControlClosure
import Mathlib.Analysis.Matrix.Spectrum

/-! Compact Pauli control supplies every projective unary preparation in actual
forward closure. No inference from mere infinitude to complex openness is used. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume PhysicalFlowClosure ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
noncomputable local instance compactOrbitNormedAlgebraRat : NormedAlgebra ℚ UnaryMatrix := NormedAlgebra.restrictScalars ℚ ℂ UnaryMatrix

/-- A Hermitian involution exponentiates to its imaginary multiple at π/2. -/
theorem exp_half_pi_involution (A : UnaryMatrix) (hA : A.IsHermitian) (hsq : A * A = 1) :
    NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • (Complex.I • A)) = Complex.I • A := by
  let V := hA.eigenvectorUnitary
  let u : UnaryMatrixˣ := ⟨V, (V : UnaryMatrix).conjTranspose,
    Unitary.coe_mul_star_self V, Unitary.coe_star_mul_self V⟩
  let D : UnaryMatrix := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hd : unaryConj u D = A := by
    simpa only [unaryConj,u,Units.val_mk,Units.inv_mk,D,V,
      Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem.symm
  have hinj : Function.Injective (unaryConj u) := by
    intro X Y h
    have he := congrArg (unaryConj u⁻¹) h
    simp only [unaryConj, inv_inv, ← mul_assoc, Units.inv_mul, one_mul] at he
    simpa only [mul_assoc, Units.inv_mul, mul_one] using he
  have hDsq : D * D = 1 := hinj (by rw [unaryConj_mul,hd,hsq,unaryConj_one])
  have heig (i : Fin 2) : hA.eigenvalues i = 1 ∨ hA.eigenvalues i = -1 := by
    have he := congrArg (fun M : UnaryMatrix => (M i i).re) hDsq
    simp [D, Matrix.diagonal_mul_diagonal] at he
    have hfac : (hA.eigenvalues i - 1) * (hA.eigenvalues i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have heD : NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • (Complex.I • D)) = Complex.I • D := by
    dsimp only [D]
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rcases heig i with hp | hm
      · simp [hp, ← Complex.exp_eq_exp_ℂ, Complex.exp_pi_div_two_mul_I]
      · simp [hm, ← Complex.exp_eq_exp_ℂ, show -(↑Real.pi / 2 * Complex.I) =
          -↑Real.pi / 2 * Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]
    · simp [Matrix.diagonal_apply, hij]
  rw [← hd, ← unaryConj_smul, ← unaryConj_smul]
  change NormedSpace.exp ((u : UnaryMatrix) * _ * (↑(u⁻¹) : UnaryMatrix)) = _
  rw [NormedSpace.exp_units_conj, heD]
  rfl

theorem physicalUnaryClosure_smul (G : Library) {M : UnaryMatrix}
    (hM : M ∈ physicalUnaryClosure G) (c : ℂ) (hc : c ≠ 0) :
    c • M ∈ physicalUnaryClosure G := by
  change c • unaryToPhysical M ∈ physicalClosure G 1
  exact PhysicalTensorFlows.smul_mem_closure c hc hM

/-- Full skew directions supply every unit Hermitian Pauli reflection in actual
forward closure, via an exponential and an external projective scalar. -/
theorem unit_pauli_mem_physicalClosure (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤) {n : Vector} (hn : n ⬝ᵥ n = 1) :
    pauli n ∈ physicalUnaryClosure G := by
  have hsk : skewPauli n ∈ physicalUnaryLie G := by
    change n ∈ skewDirections (physicalUnaryLie G)
    rw [hK]; trivial
  have he := hsk.1 (Real.pi / 2)
  have hexp : NormedSpace.exp ((Real.pi / 2 : ℝ) • skewPauli n) = Complex.I • pauli n := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact exp_half_pi_involution (pauli n) (pauli_adjoint n) (by simp [pauli_sq, hn])
  have hI : Complex.I • pauli n ∈ physicalUnaryClosure G := by
    change unaryToPhysical (Complex.I • pauli n) ∈ physicalClosure G 1
    rw [← hexp, unaryToPhysical_exp, map_smul]
    exact he
  simpa [smul_smul] using physicalUnaryClosure_smul G hI (-Complex.I) (by simp)

/-- Nonzero Pauli directions differ from unit directions only by a permitted
external scalar, so normalization does not demand a physical gate. -/
theorem pauli_mem_physicalClosure (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤) {n : Vector} (hn : n ≠ 0) :
    pauli n ∈ physicalUnaryClosure G := by
  obtain ⟨m,hm,hline,hplane⟩ := exists_unit_axis_same_line_plane hn
  have hnmem : n ∈ Submodule.span ℝ {m} := by rw [hline]; exact Submodule.subset_span (by simp)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hnmem
  have hr0 : r ≠ 0 := by intro hz; apply hn; rw [← hr,hz,zero_smul]
  rw [← hr,pauli_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact physicalUnaryClosure_smul G (unit_pauli_mem_physicalClosure G hK hm) r (by exact_mod_cast hr0)

/-- The physical rectangular state corresponding to a two-coordinate vector. -/
def unaryVectorState (v : Fin 2 → ℂ) : Matrix (Bits 1) (Bits 0) ℂ :=
  fun y _ => v (unaryIndex.symm y)

theorem unaryVectorState_mul (M : UnaryMatrix) (v : Fin 2 → ℂ) :
    unaryToPhysical M * unaryVectorState v = unaryVectorState (M *ᵥ v) := by
  ext y x
  change (∑ i : Bits 1, M (unaryIndex.symm y) (unaryIndex.symm i) * v (unaryIndex.symm i)) = _
  rw [← unaryIndex.sum_comp]
  simp [unaryVectorState, Matrix.mulVec, dotProduct]

theorem unaryVectorState_basis_mem (G : Library) :
    unaryVectorState ![1,0] ∈ CoherentControl.rectangularClosure G 0 1 := by
  have he : unaryVectorState ![1,0] = (LiveWireNetwork.prepare G (fun _ : Fin 1 => false)).matrix := by
    ext y x
    simp [unaryVectorState, unaryIndex, LiveWireNetwork.prepare_matrix]
    have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
    conv_rhs => rw [hy]
    cases h : y 0 <;> simp [h, finTwoEquiv]
    decide
  rw [he]
  exact CoherentControl.rectangular_actual_mem _

/-- Every Pauli reflection sends the computational preparation into forward
rectangular closure by actual composition, even when only a limiting gate exists. -/
theorem pauli_column_mem (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤) {n : Vector} (hn : n ≠ 0) :
    unaryVectorState ((pauli n) *ᵥ ![1,0]) ∈ CoherentControl.rectangularClosure G 0 1 := by
  rw [← unaryVectorState_mul]
  exact CoherentControl.rectangular_mul (pauli_mem_physicalClosure G hK hn)
    (unaryVectorState_basis_mem G)

/-- Full compact Pauli directions imply every nonzero unary vector is in actual
forward projective rectangular closure. This is the required full CP¹ orbit,
proved by explicit Pauli reflections rather than assumed ray availability. -/
theorem all_unary_vectors_of_skew_top (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    unaryVectorState v ∈ CoherentControl.rectangularClosure G 0 1 := by
  by_cases ha : v 0 = 0
  · have hb : v 1 ≠ 0 := by
      intro hb
      apply hv
      ext i; fin_cases i <;> simp [ha,hb]
    have hx : (![1,0,0] : Vector) ≠ 0 := by
      intro h; have he := congrArg (fun n : Vector => n 0) h; norm_num at he
    have h := CoherentControl.rectangular_smul (pauli_column_mem G hK hx) (v 1) hb
    convert h using 1
    ext y x
    change v (unaryIndex.symm y) = v 1 * ((pauli ![1,0,0]) *ᵥ ![1,0]) (unaryIndex.symm y)
    generalize unaryIndex.symm y = i
    fin_cases i <;> simp [pauli,ha]
  · let n : Vector := ![(v 1 * star (v 0)).re, (v 1 * star (v 0)).im, Complex.normSq (v 0)]
    have hn : n ≠ 0 := by
      intro hz
      have he := congrArg (fun w : Vector => w 2) hz
      have hz' : Complex.normSq (v 0) = 0 := by simpa [n] using he
      exact ha (Complex.normSq_eq_zero.mp hz')
    have hcol : (pauli n) *ᵥ ![1,0] = star (v 0) • v := by
      ext i
      fin_cases i <;> apply Complex.ext <;>
        simp [n, pauli, Complex.normSq_apply, Complex.mul_re,Complex.mul_im] <;> ring
    have h := CoherentControl.rectangular_smul (pauli_column_mem G hK hn)
      (star (v 0))⁻¹ (inv_ne_zero (star_ne_zero.mpr ha))
    rw [hcol] at h
    convert h using 1
    ext y x
    change v (unaryIndex.symm y) = (star (v 0))⁻¹ * (star (v 0) * v (unaryIndex.symm y))
    rw [← mul_assoc,inv_mul_cancel₀ (star_ne_zero.mpr ha),one_mul]

/-- Coordinate-free rectangular-state form of the compact orbit conclusion. -/
theorem all_unary_states_of_skew_top (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤)
    (S : Matrix (Bits 1) (Bits 0) ℂ) (hS : S ≠ 0) :
    S ∈ CoherentControl.rectangularClosure G 0 1 := by
  let v : Fin 2 → ℂ := fun i => S (unaryIndex i) Fin.elim0
  have he : unaryVectorState v = S := by
    ext y x
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    simp [unaryVectorState,v,hx]
  have hv : v ≠ 0 := by
    intro hz
    apply hS
    rw [← he,hz]
    rfl
  rw [← he]
  exact all_unary_vectors_of_skew_top G hK v hv

end AmplitudeNorm.CoherentUnaryLieRecovery
