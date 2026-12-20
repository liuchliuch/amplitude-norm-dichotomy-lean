import AmplitudeNorm.PhysicalFlowClosure
import AmplitudeNorm.PauliAlgebra

/-! Squared-adjoint spectral filters for the unary-to-three-wire bridge.
These filters preserve any actual real Lie algebra containing the chosen local
controls. No assertion that an entangler has a nonlocal coefficient is assumed
as a theorem, and no physical restriction/exponentiation is hidden here. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The paper's operator `(1/4) ad L ^ 2`, real-linear even in complex coordinates. -/
def quarterAd (L M : QMatrix n) : QMatrix n := (1 / 4 : ℝ) • ⁅L, ⁅L, M⁆⁆

/-- Choose the zero or one eigenspace of the squared adjoint. -/
def spectralFilter (L : QMatrix n) (bit : Bool) (M : QMatrix n) : QMatrix n :=
  if bit then quarterAd L M else M - quarterAd L M

theorem quarterAd_mem (H : LieSubalgebra ℝ (QMatrix n))
    {L M : QMatrix n} (hL : L ∈ H) (hM : M ∈ H) : quarterAd L M ∈ H :=
  H.smul_mem _ (H.lie_mem hL (H.lie_mem hL hM))

theorem spectralFilter_mem (H : LieSubalgebra ℝ (QMatrix n))
    {L M : QMatrix n} (hL : L ∈ H) (bit : Bool) (hM : M ∈ H) :
    spectralFilter L bit M ∈ H := by
  cases bit
  · exact H.sub_mem hM (quarterAd_mem H hL hM)
  · exact quarterAd_mem H hL hM

theorem quarterAd_add (L M N : QMatrix n) :
    quarterAd L (M + N) = quarterAd L M + quarterAd L N := by
  simp [quarterAd, lie_add, smul_add]

theorem quarterAd_smul (L M : QMatrix n) (c : ℝ) :
    quarterAd L (c • M) = c • quarterAd L M := by
  simp only [quarterAd, lie_smul]
  exact smul_comm _ _ _

theorem spectralFilter_add (L M N : QMatrix n) (bit : Bool) :
    spectralFilter L bit (M + N) = spectralFilter L bit M + spectralFilter L bit N := by
  cases bit <;> simp [spectralFilter, quarterAd_add] <;> abel

theorem spectralFilter_smul (L M : QMatrix n) (bit : Bool) (c : ℝ) :
    spectralFilter L bit (c • M) = c • spectralFilter L bit M := by
  cases bit <;> simp [spectralFilter, quarterAd_smul, smul_sub]

@[simp] theorem quarterAd_zero (L : QMatrix n) : quarterAd L 0 = 0 := by
  simp [quarterAd]

@[simp] theorem spectralFilter_zero (L : QMatrix n) (bit : Bool) :
    spectralFilter L bit 0 = 0 := by cases bit <;> simp [spectralFilter]

/-- A simultaneous eigenvector is retained exactly when its binary label matches. -/
theorem spectralFilter_eigen (L M : QMatrix n) (wanted actual : Bool)
    (h : quarterAd L M = if actual then M else 0) :
    spectralFilter L wanted M = if wanted = actual then M else 0 := by
  cases wanted <;> cases actual <;> simp_all [spectralFilter]

/-- Finite iteration of these genuinely Lie-preserving operations. -/
def filterWord : List (QMatrix n × Bool) → QMatrix n → QMatrix n
  | [], M => M
  | (L, b) :: rest, M => filterWord rest (spectralFilter L b M)

theorem filterWord_mem (H : LieSubalgebra ℝ (QMatrix n))
    (word : List (QMatrix n × Bool)) (hword : ∀ x ∈ word, x.1 ∈ H)
    {M : QMatrix n} (hM : M ∈ H) : filterWord word M ∈ H := by
  induction word generalizing M with
  | nil => exact hM
  | cons a rest ih =>
    exact ih (fun x hx => hword x (List.mem_cons_of_mem _ hx))
      (spectralFilter_mem H (hword a (List.mem_cons_self)) a.2 hM)

@[simp] theorem filterWord_zero (word : List (QMatrix n × Bool)) : filterWord word 0 = 0 := by
  induction word with
  | nil => rfl
  | cons a rest ih => simpa [filterWord] using ih

theorem filterWord_add (word : List (QMatrix n × Bool)) (M N : QMatrix n) :
    filterWord word (M + N) = filterWord word M + filterWord word N := by
  induction word generalizing M N with
  | nil => rfl
  | cons a rest ih => simp only [filterWord, spectralFilter_add, ih]

theorem filterWord_smul (word : List (QMatrix n × Bool)) (M : QMatrix n) (c : ℝ) :
    filterWord word (c • M) = c • filterWord word M := by
  induction word generalizing M with
  | nil => rfl
  | cons a rest ih => simp only [filterWord, spectralFilter_smul, ih]

/-- Any common eigenvector survives if and only if every requested bit matches.
No commutation premise is needed: this follows directly on joint eigenvectors. -/
theorem filterWord_eigen (word : List (QMatrix n × Bool)) (M : QMatrix n)
    (label : QMatrix n → Bool)
    (heigen : ∀ x ∈ word, quarterAd x.1 M = if label x.1 then M else 0) :
    filterWord word M = if ∀ x ∈ word, x.2 = label x.1 then M else 0 := by
  induction word with
  | nil => simp [filterWord]
  | cons a rest ih =>
    rw [filterWord, spectralFilter_eigen a.1 M a.2 (label a.1)
      (heigen a (List.mem_cons_self))]
    by_cases ha : a.2 = label a.1
    · simp only [ha, if_true]
      rw [ih (fun x hx => heigen x (List.mem_cons_of_mem _ hx))]
      simp_all only [List.mem_cons, forall_eq_or_imp, true_and]
    · simp [ha]

/-- Commuting directions have squared-adjoint eigenvalue zero. -/
theorem quarterAd_of_commute (L M : QMatrix n) (h : L * M = M * L) :
    quarterAd L M = 0 := by
  have hc : ⁅L, M⁆ = 0 := sub_eq_zero.mpr h
  simp [quarterAd, hc]

/-- Anticommuting directions have squared-adjoint eigenvalue one when the
local control is an involution. This applies to placed X and Z controls. -/
theorem quarterAd_of_anticommute (L M : QMatrix n) (hL : L * L = 1)
    (h : L * M = -(M * L)) : quarterAd L M = M := by
  have hleft : L * (L * M) = M := by rw [← mul_assoc, hL, one_mul]
  have hright : M * L * L = M := by rw [mul_assoc, hL, mul_one]
  have hmid : L * M * L = -M := by rw [h, neg_mul, hright]
  have he : ⁅L, ⁅L, M⁆⁆ = (4 : ℝ) • M := by
    change L * (L * M - M * L) - (L * M - M * L) * L = _
    rw [mul_sub, sub_mul, hleft, ← mul_assoc, hmid, hright]
    module
  rw [quarterAd, he, smul_smul]
  norm_num

/-- A finite filter word acts termwise on a finite real linear expansion. -/
theorem filterWord_sum {ι : Type*} (s : Finset ι)
    (word : List (QMatrix n × Bool)) (v : ι → QMatrix n) :
    filterWord word (∑ j ∈ s, v j) = ∑ j ∈ s, filterWord word (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp [Finset.sum_insert hj, filterWord_add, ih]

/-- Actual coefficient isolation. The explicitly supplied finite expansion and
separating eigenlabels can be instantiated by tensor strings. The conclusion
lies in the same Lie algebra as the original vector, not an enlarged algebra. -/
theorem isolate_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : LieSubalgebra ℝ (QMatrix n)) (basis : ι → QMatrix n) (c : ι → ℝ)
    (word : List (QMatrix n × Bool)) (label : ι → QMatrix n → Bool) (chosen : ι)
    (hword : ∀ x ∈ word, x.1 ∈ H)
    (heigen : ∀ j x, x ∈ word → quarterAd x.1 (basis j) =
      if label j x.1 then basis j else 0)
    (hseparate : ∀ j, (∀ x ∈ word, x.2 = label j x.1) ↔ j = chosen)
    (hv : (∑ j, c j • basis j) ∈ H) : c chosen • basis chosen ∈ H := by
  have hm := filterWord_mem H word hword hv
  rw [filterWord_sum] at hm
  have he : ∀ j, filterWord word (c j • basis j) =
      if j = chosen then c j • basis j else 0 := by
    intro j
    rw [filterWord_smul, filterWord_eigen word (basis j) (label j)
      (fun x hx => heigen j x hx)]
    simp only [hseparate]
    split_ifs <;> simp
  simp_rw [he] at hm
  simpa using hm

/-- Nonzero real coefficients can be removed within the same real Lie algebra. -/
theorem remove_real_coefficient (H : LieSubalgebra ℝ (QMatrix n))
    (c : ℝ) (hc : c ≠ 0) (M : QMatrix n) (h : c • M ∈ H) : M ∈ H := by
  have hm := H.smul_mem c⁻¹ h
  simpa [smul_smul, hc] using hm

open PauliCentralizer PauliAlgebra

/-- Literal binary Pauli strings have the expected X-adjoint eigenvalues. -/
theorem quarterAd_X_string (q a b : Bits n) :
    quarterAd (X q) (X a * Z b) =
      if sign b q = 1 then 0 else X a * Z b := by
  have hl : X q * (X a * Z b) = X (xorBits a q) * Z b := by
    rw [← mul_assoc, X_xor, xorBits_comm q a]
  have hr : (X a * Z b) * X q = sign b q • (X (xorBits a q) * Z b) := by
    rw [mul_assoc, ZX_commute, Matrix.mul_smul, ← mul_assoc, X_xor]
  rcases sign_eq_one_or_neg_one b q with h | h
  · rw [if_pos h]
    exact quarterAd_of_commute _ _ (by rw [hl, hr, h, one_smul])
  · rw [if_neg (by rw [h]; norm_num)]
    apply quarterAd_of_anticommute _ _ (X_mul_self q)
    rw [hl, hr, h, neg_one_smul, neg_neg]

/-- Literal binary Pauli strings have the expected Z-adjoint eigenvalues. -/
theorem quarterAd_Z_string (q a b : Bits n) :
    quarterAd (Z q) (X a * Z b) =
      if sign q a = 1 then 0 else X a * Z b := by
  have hl : Z q * (X a * Z b) = sign q a • (X a * Z (xorBits b q)) := by
    rw [← mul_assoc, ZX_commute, Matrix.smul_mul, mul_assoc, Z_xor,
      xorBits_comm q b]
  have hr : (X a * Z b) * Z q = X a * Z (xorBits b q) := by
    rw [mul_assoc, Z_xor]
  rcases sign_eq_one_or_neg_one q a with h | h
  · rw [if_pos h]
    exact quarterAd_of_commute _ _ (by rw [hl, hr, h, one_smul])
  · rw [if_neg (by rw [h]; norm_num)]
    apply quarterAd_of_anticommute _ _ (Z_mul_self q)
    rw [hl, hr, h, neg_one_smul]

/-- In complex coordinates real linear closure plus an imaginary companion
permits arbitrary complex scalar multiplication of that particular direction. -/
theorem complex_smul_mem_of_pair (H : LieSubalgebra ℝ (QMatrix n))
    (M : QMatrix n) (hM : M ∈ H) (hiM : Complex.I • M ∈ H) (z : ℂ) : z • M ∈ H := by
  have hm := H.add_mem (H.smul_mem z.re hM) (H.smul_mem z.im hiM)
  convert hm using 1
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← add_mul]
  congr 1
  exact (Complex.re_add_im z).symm

/-- Complex coefficient normalization uses both companions, not a spurious
complex-linear structure on a real Lie algebra. -/
theorem remove_complex_coefficient (H : LieSubalgebra ℝ (QMatrix n))
    (c : ℂ) (hc : c ≠ 0) (M : QMatrix n)
    (h : c • M ∈ H) (hi : Complex.I • (c • M) ∈ H) :
    M ∈ H ∧ Complex.I • M ∈ H := by
  constructor
  · simpa [smul_smul, hc] using complex_smul_mem_of_pair H (c • M) h hi c⁻¹
  · have hm := complex_smul_mem_of_pair H (c • M) h hi (Complex.I * c⁻¹)
    simpa [smul_smul, mul_assoc, hc] using hm

/-- The imaginary companion is manufactured using the imaginary local control
and the same double bracket. No imaginary scalar closure is postulated. -/
theorem imaginary_mem_of_local_control (H : LieSubalgebra ℝ (QMatrix n))
    (L M : QMatrix n) (hL : L ∈ H) (hiL : Complex.I • L ∈ H)
    (hM : M ∈ H) (heigen : quarterAd L M = M) : Complex.I • M ∈ H := by
  have hm := H.smul_mem (1 / 4 : ℝ) (H.lie_mem hiL (H.lie_mem hL hM))
  have he : (1 / 4 : ℝ) • ⁅Complex.I • L, ⁅L, M⁆⁆ =
      Complex.I • quarterAd L M := by
    simp only [quarterAd, smul_lie]
    exact smul_comm _ _ _
  rwa [he, heigen] at hm

def siteBit (i : Fin n) : Bits n := fun j => decide (j = i)

theorem sign_comm (a b : Bits n) : sign a b = sign b a := by
  unfold sign
  apply Finset.prod_congr rfl
  intro i hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb]

/-- Explicit local X eigenbit is the Z-label at the same site. -/
theorem quarterAd_site_X (i : Fin n) (a b : Bits n) :
    quarterAd (X (siteBit i)) (X a * Z b) = if b i then X a * Z b else 0 := by
  rw [quarterAd_X_string, sign_comm b]
  change (if sign (fun j => decide (j = i)) b = 1 then 0 else X a * Z b) = _
  rw [sign_single]
  cases hb : b i <;> norm_num

/-- Explicit local Z eigenbit is the X-label at the same site. -/
theorem quarterAd_site_Z (i : Fin n) (a b : Bits n) :
    quarterAd (Z (siteBit i)) (X a * Z b) = if a i then X a * Z b else 0 := by
  rw [quarterAd_Z_string]
  change (if sign (fun j => decide (j = i)) a = 1 then 0 else X a * Z b) = _
  rw [sign_single]
  cases ha : a i <;> norm_num

/-- Two commuting binary selectors give each site's four coordinate projectors.
The representation XZ differs from the paper's J only by a harmless real sign. -/
def siteFilter (i : Fin n) (a b : Bool) (M : QMatrix n) : QMatrix n :=
  spectralFilter (Z (siteBit i)) a (spectralFilter (X (siteBit i)) b M)

theorem siteFilter_mem (H : LieSubalgebra ℝ (QMatrix n)) (i : Fin n)
    (hX : X (siteBit i) ∈ H) (hZ : Z (siteBit i) ∈ H)
    (a b : Bool) {M : QMatrix n} (hM : M ∈ H) : siteFilter i a b M ∈ H :=
  spectralFilter_mem H hZ a (spectralFilter_mem H hX b hM)

@[simp] theorem siteFilter_zero (i : Fin n) (a b : Bool) : siteFilter i a b 0 = 0 := by
  simp [siteFilter]

theorem siteFilter_string (i : Fin n) (wantedA wantedB : Bool) (a b : Bits n) :
    siteFilter i wantedA wantedB (X a * Z b) =
      if wantedA = a i ∧ wantedB = b i then X a * Z b else 0 := by
  rw [siteFilter, spectralFilter_eigen _ _ wantedB (b i) (quarterAd_site_X i a b)]
  by_cases hb : wantedB = b i
  · rw [if_pos hb, spectralFilter_eigen _ _ wantedA (a i) (quarterAd_site_Z i a b)]
    simp [hb]
  · simp [hb]

/-- Select a tensor coordinate by applying local squared-adjoint projectors. -/
def tensorFilter (sites : List (Fin n)) (a b : Bits n) (M : QMatrix n) : QMatrix n :=
  match sites with
  | [] => M
  | i :: rest => tensorFilter rest a b (siteFilter i (a i) (b i) M)

theorem tensorFilter_mem (H : LieSubalgebra ℝ (QMatrix n))
    (hX : ∀ i, X (siteBit i) ∈ H) (hZ : ∀ i, Z (siteBit i) ∈ H)
    (sites : List (Fin n)) (a b : Bits n) {M : QMatrix n} (hM : M ∈ H) :
    tensorFilter sites a b M ∈ H := by
  induction sites generalizing M with
  | nil => exact hM
  | cons i rest ih => exact ih (siteFilter_mem H i (hX i) (hZ i) _ _ hM)

@[simp] theorem tensorFilter_zero (sites : List (Fin n)) (a b : Bits n) :
    tensorFilter sites a b 0 = 0 := by
  induction sites with
  | nil => rfl
  | cons i rest ih => simpa [tensorFilter] using ih

/-- Full concrete tensor-string coordinate isolation, with no spectral premises. -/
theorem tensorFilter_string (sites : List (Fin n)) (a b c d : Bits n) :
    tensorFilter sites a b (X c * Z d) =
      if ∀ i ∈ sites, a i = c i ∧ b i = d i then X c * Z d else 0 := by
  induction sites with
  | nil => simp [tensorFilter]
  | cons i rest ih =>
    rw [tensorFilter, siteFilter_string]
    by_cases h : a i = c i ∧ b i = d i
    · rw [if_pos h, ih]
      simp [h]
    · simp [h]

/-- Iterating over all wires leaves precisely the requested Pauli coordinate. -/
theorem tensorFilter_all_string (a b c d : Bits n) :
    tensorFilter (List.ofFn (fun i : Fin n => i)) a b (X c * Z d) =
      if a = c ∧ b = d then X c * Z d else 0 := by
  rw [tensorFilter_string]
  have he : (∀ i ∈ List.ofFn (fun i : Fin n => i), a i = c i ∧ b i = d i) ↔
      a = c ∧ b = d := by
    simp only [List.mem_ofFn, exists_eq, forall_true_left]
    constructor
    · intro h
      exact ⟨funext (fun i => (h i).1), funext (fun i => (h i).2)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  simp only [he]

theorem quarterAd_complex_smul (L M : QMatrix n) (c : ℂ) :
    quarterAd L (c • M) = c • quarterAd L M := by
  simp only [quarterAd, lie_smul]
  exact smul_comm _ _ _

theorem spectralFilter_complex_smul (L M : QMatrix n) (bit : Bool) (c : ℂ) :
    spectralFilter L bit (c • M) = c • spectralFilter L bit M := by
  cases bit <;> simp [spectralFilter, quarterAd_complex_smul, smul_sub]

theorem tensorFilter_complex_smul (sites : List (Fin n)) (a b : Bits n)
    (M : QMatrix n) (c : ℂ) :
    tensorFilter sites a b (c • M) = c • tensorFilter sites a b M := by
  induction sites generalizing M with
  | nil => rfl
  | cons i rest ih =>
    simp only [tensorFilter, siteFilter, spectralFilter_complex_smul, ih]

theorem tensorFilter_add (sites : List (Fin n)) (a b : Bits n) (M N : QMatrix n) :
    tensorFilter sites a b (M + N) = tensorFilter sites a b M + tensorFilter sites a b N := by
  induction sites generalizing M N with
  | nil => rfl
  | cons i rest ih =>
    simp only [tensorFilter, siteFilter, spectralFilter_add, ih]

theorem tensorFilter_sum {ι : Type*} (s : Finset ι) (sites : List (Fin n))
    (a b : Bits n) (v : ι → QMatrix n) :
    tensorFilter sites a b (∑ j ∈ s, v j) = ∑ j ∈ s, tensorFilter sites a b (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp [Finset.sum_insert hj, tensorFilter_add, ih]

/-- Exact coordinate extraction from an arbitrary tensor-string expansion. The
only controls required are the actual local X and Z directions. Coefficients
may be complex although the containing Lie algebra is only real-linear. -/
theorem tensor_coefficient_mem (H : LieSubalgebra ℝ (QMatrix n))
    (hX : ∀ i, X (siteBit i) ∈ H) (hZ : ∀ i, Z (siteBit i) ∈ H)
    (c : Bits n × Bits n → ℂ)
    (hM : (∑ p, c p • (X p.1 * Z p.2)) ∈ H) (a b : Bits n) :
    c (a, b) • (X a * Z b) ∈ H := by
  classical
  have hm := tensorFilter_mem H hX hZ (List.ofFn (fun i : Fin n => i)) a b hM
  rw [tensorFilter_sum] at hm
  simp_rw [tensorFilter_complex_smul, tensorFilter_all_string] at hm
  have he : ∀ p : Bits n × Bits n,
      c p • (if a = p.1 ∧ b = p.2 then X p.1 * Z p.2 else 0) =
      if p = (a,b) then c (a,b) • (X a * Z b) else 0 := by
    intro p
    by_cases hp : p = (a,b)
    · subst p; simp
    · have hn : ¬ (a = p.1 ∧ b = p.2) := by
        rintro ⟨ha,hb⟩
        exact hp (Prod.ext ha.symm hb.symm)
      simp [hp, hn]
  simp_rw [he] at hm
  simpa using hm

/-- Physical specialization: filtering does not enlarge the genuine forward
Lie algebra and retains the entire exponential flow of the extracted term. -/
theorem tensor_coefficient_physical_flow (G : Library)
    (hX : ∀ i : Fin n, X (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n)
    (hZ : ∀ i : Fin n, Z (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n)
    (c : Bits n × Bits n → ℂ)
    (hM : (∑ p, c p • (X p.1 * Z p.2)) ∈ PhysicalFlowClosure.physicalLie G n)
    (a b : Bits n) (t : ℝ) :
    NormedSpace.exp (t • (c (a,b) • (X a * Z b))) ∈ PhysicalFlowClosure.physicalClosure G n :=
  tensor_coefficient_mem (PhysicalFlowClosure.physicalLie G n) hX hZ c hM a b t

end AmplitudeNorm.ThreeWireControlRecovery
