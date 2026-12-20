import AmplitudeNorm.CompactGHZProduct

/-! The final marginal-collapse step of the GHZ argument, in coordinate
normal form. The state is scaled by √2, so the reduced diagonal entries
are one rather than one half.

The unrestricted reduction is completed in `CompactGHZReduction`, and the
standard I/2 normalization is proved in `CompactGHZClassification`. This
file supplies the final normal-form algebra used by those complete proofs. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ

/-- Coefficients of `|000⟩ + a|101⟩ + b|110⟩ + c|111⟩`. -/
def normalForm (a b c : ℂ) (i j k : Fin 2) : ℂ :=
  if i = 0 then (if j = 0 ∧ k = 0 then 1 else 0)
  else if j = 0 then (if k = 0 then 0 else a)
  else if k = 0 then b else c

/-- An ordinary coordinate partial trace over the first and third factors. -/
def secondMarginal (s : Fin 2 → Fin 2 → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun j j' => ∑ i, ∑ k, s i j k * star (s i j' k)

/-- An ordinary coordinate partial trace over the first and second factors. -/
def thirdMarginal (s : Fin 2 → Fin 2 → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun k k' => ∑ i, ∑ j, s i j k * star (s i j k')

/-- Ordinary first reduced matrix. -/
def firstMarginal (s : Fin 2 → Fin 2 → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i i' => ∑ j, ∑ k, s i j k * star (s i' j k)

/-- Maximal mixing on the first qubit provides an actual nonzero product
vector in the span of its two coefficient slices. -/
theorem firstMarginal_contains_product (s : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (r : ℂ) (hr : r ≠ 0) (hm : firstMarginal s = r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (a b : ℂ) (u v : Fin 2 → ℂ),
      (a ≠ 0 ∨ b ≠ 0) ∧ u ≠ 0 ∧ v ≠ 0 ∧
      ∀ j k, a * s 0 j k + b * s 1 j k = u j * v k := by
  have hflat : LinearIndependent ℂ (fun i (p : Fin 2 × Fin 2) => s i p.1 p.2) := by
    apply independent_of_scalar_gram _ r hr
    intro i l
    rw [Fintype.sum_prod_type]
    have h := congrFun (congrFun hm i) l
    simpa [firstMarginal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite] using h
  have hslice : LinearIndependent ℂ ![s 0, s 1] := by
    rw [Fintype.linearIndependent_iff] at hflat ⊢
    intro g hg i
    apply hflat g _ i
    funext p
    have h := congrFun (congrFun hg p.1) p.2
    simpa [Fin.sum_univ_two] using h
  exact independent_pencil_contains_product (s 0) (s 1) hslice

/-- In the product-vector normal form the second and third maximally
mixed marginals remove all amplitudes except the two GHZ amplitudes. -/
theorem normalForm_marginal_collapse (a b c : ℂ)
    (h₂ : secondMarginal (normalForm a b c) = 1)
    (h₃ : thirdMarginal (normalForm a b c) = 1) :
    a = 0 ∧ b = 0 ∧ Complex.normSq c = 1 := by
  have ha := congrFun (congrFun h₂ 0) 0
  have hb := congrFun (congrFun h₃ 0) 0
  have hc := congrFun (congrFun h₂ 1) 1
  simp [secondMarginal, thirdMarginal, normalForm, Fin.sum_univ_two] at ha hb hc
  refine ⟨ha, hb, ?_⟩
  subst b
  simp only [zero_mul, zero_add] at hc
  have hre := congrArg Complex.re hc
  simpa [Complex.mul_re, Complex.normSq_apply] using hre

/-- The surviving phase can be removed by a diagonal unitary on the first
coordinate. This explicit coefficient identity avoids treating that change
of coordinates as a physical gadget. -/
theorem normalForm_phase_correction (c : ℂ) (hc : Complex.normSq c = 1) :
    ∀ i j k, (if i = 0 then 1 else star c) * normalForm 0 0 c i j k =
      normalForm 0 0 1 i j k := by
  intro i j k
  have hp : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj]
    exact_mod_cast hc
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [normalForm, hp]

/-- The phase correction is a genuine mathematical unitary matrix. -/
def phaseMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, (starRingEnd ℂ) c]

theorem phaseMatrix_unitary (c : ℂ) (hc : Complex.normSq c = 1) :
    (phaseMatrix c).conjTranspose * phaseMatrix c = 1 ∧
    phaseMatrix c * (phaseMatrix c).conjTranspose = 1 := by
  have h₁ : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast hc
  have h₂ : (starRingEnd ℂ) c * c = 1 := by rw [mul_comm]; exact h₁
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [phaseMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      h₁, h₂]

/-- Complete unitary correction once the product-vector normal form has
been reached: both unitarity identities and all transformed coefficients. -/
theorem normalForm_unitary_to_ghz (a b c : ℂ)
    (h₂ : secondMarginal (normalForm a b c) = 1)
    (h₃ : thirdMarginal (normalForm a b c) = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      ∀ i j k, ∑ l, U i l * normalForm a b c l j k = normalForm 0 0 1 i j k := by
  obtain ⟨rfl, rfl, hc⟩ := normalForm_marginal_collapse a b c h₂ h₃
  refine ⟨phaseMatrix c, (phaseMatrix_unitary c hc).1, (phaseMatrix_unitary c hc).2, ?_⟩
  intro i j k
  have h := normalForm_phase_correction c hc i j k
  fin_cases i <;> simpa [phaseMatrix, Matrix.diagonal, Fin.sum_univ_two] using h

end AmplitudeNorm.CompactGHZ
