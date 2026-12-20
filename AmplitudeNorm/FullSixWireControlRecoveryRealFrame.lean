import AmplitudeNorm.FullSixWireControlResumeNoCapCompiler

/-! Actual cap realness in the paper's one common diagonal frame. Native phases
are propagated through actual circuits and computational boundaries, not limits. -/
noncomputable section
namespace AmplitudeNorm.FullSixWireControlRecovery
open FullSixWireControlResume FullSixWireControl CircuitUnitarity ProductMachineSemantics
open scoped BigOperators

/-- The common-real-frame conclusion of the coherent structural branch. -/
def NativeProjectivelyReal (D : DiagonalUnaryFrame) (G : Library) : Prop :=
  ∀ g, ∃ c : ℂ, c ≠ 0 ∧ ∀ y x, (c * D.conjugate (G.matrix g) y x).im = 0

theorem real_mul {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a*b).im = 0 := by
  simp [Complex.mul_im,ha,hb]

theorem real_sum {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (h : ∀ i, (f i).im = 0) : (∑ i, f i).im = 0 := by
  simp only [Complex.im_sum,h,Finset.sum_const_zero]

theorem real_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, (f i).im = 0) : (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact real_mul (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem placed_projectively_real (D : DiagonalUnaryFrame) {G : Library}
    (hG : NativeProjectivelyReal D G) {n : ℕ} (p : PlacedGate G n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y x, (c * D.conjugate p.matrix y x).im = 0 := by
  obtain ⟨c,hc,hr⟩ := hG p.gate
  refine ⟨c,hc,?_⟩
  intro y x
  rw [placed_eq_lift,D.conjugate_lift]
  unfold liftMatrix
  split_ifs
  · exact hr _ _
  · simp

theorem circuit_projectively_real (D : DiagonalUnaryFrame) {G : Library}
    (hG : NativeProjectivelyReal D G) {n : ℕ} (C : Circuit G n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y x, (c * D.conjugate C.eval y x).im = 0 := by
  induction C with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    intro y x
    simp only [Circuit.eval_nil, D.conjugate_one, one_mul, Matrix.one_apply]
    split_ifs <;> simp
  | cons p ps ih =>
    obtain ⟨a,ha,hA⟩ := ih
    obtain ⟨b,hb,hB⟩ := placed_projectively_real D hG p
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    intro y x
    rw [Circuit.eval_cons,D.conjugate_mul,Matrix.mul_apply,Finset.mul_sum]
    apply real_sum
    intro k
    have he : (a*b) * (D.conjugate (Circuit.eval ps) y k * D.conjugate p.matrix k x) =
        (a * D.conjugate (Circuit.eval ps) y k) * (b * D.conjugate p.matrix k x) := by ring
    rw [he]
    exact real_mul (hA y k) (hB k x)

/-- Separate the fixed private input phase from the live input phase. -/
theorem tensorEntry_fill (D : DiagonalUnaryFrame) {m n : ℕ} (p : Fin m ↪ Fin n)
    (fixed : Bits n) (x : Bits m) :
    D.tensorEntry (fillPorts p fixed x) =
      outsideProduct p (fun _ b => D.entry b) fixed * D.tensorEntry x := by
  rw [DiagonalUnaryFrame.tensorEntry,product_split p]
  simp only [fillPorts_on_port]
  congr 1
  unfold outsideProduct
  apply Finset.prod_congr rfl
  intro i hi
  rw [fillPorts_off_port]
  simpa using hi

theorem entry_ne_zero (D : DiagonalUnaryFrame) (b : Bool) : D.entry b ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [D.unit_modulus]; norm_num)

/-- Any actual cap is projectively real after applying the common frame on
its two inputs. Private ancillas only contribute a single constant phase. -/
theorem cap_projectively_real (D : DiagonalUnaryFrame) {G : Library}
    (hG : NativeProjectivelyReal D G) (β : Gadget G 2 0) :
    ∃ ν : ℂ, ν ≠ 0 ∧ ∀ a b,
      (ν * (D.entry a * D.entry b * capCoefficient β a b)).im = 0 := by
  obtain ⟨c,hc,hr⟩ := circuit_projectively_real D hG β.circuit
  let y := fillPorts β.outputPorts β.finalBits Fin.elim0
  let q := outsideProduct β.inputPorts (fun _ b => D.entry b) β.initialBits
  have hq : q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact entry_ne_zero D _
  refine ⟨c * star (D.tensorEntry y) * q,
    mul_ne_zero (mul_ne_zero hc (star_ne_zero.mpr (D.tensorEntry_ne_zero y))) hq,?_⟩
  intro a b
  have h := hr y (fillPorts β.inputPorts β.initialBits ![a,b])
  change (c * (star (D.tensorEntry y) * capCoefficient β a b *
    D.tensorEntry (fillPorts β.inputPorts β.initialBits ![a,b]))).im = 0 at h
  rw [tensorEntry_fill D β.inputPorts β.initialBits ![a,b]] at h
  have ht : D.tensorEntry ![a,b] = D.entry a * D.entry b := by
    simp [DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_succ]
  rw [ht] at h
  convert h using 1 <;> dsimp [q] <;> congr 1 <;> ring

/-- Algebraic pivot normalization removes an arbitrary existential real phase. -/
theorem cap_algebraic_real_normalization (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) {G : Library}
    (hG : NativeProjectivelyReal D G) (β : Gadget G 2 0)
    (hβ : (capMatrix β).det ≠ 0) :
    ∃ ν : ℂ, ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ ∀ a b,
      (ν * (D.entry a * D.entry b * capCoefficient β a b)).im = 0 := by
  let C : Matrix Bool Bool ℂ := fun a b => D.entry a * D.entry b * capCoefficient β a b
  have hC : C ≠ 0 := by
    intro hz
    have he (a b : Bool) : capCoefficient β a b = 0 := by
      have h := congrArg (fun M : Matrix Bool Bool ℂ => M a b) hz
      change D.entry a * D.entry b * capCoefficient β a b = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (entry_ne_zero D a) (entry_ne_zero D b))
    exact hβ (by rw [cap_det,he,he,he,he]; simp)
  obtain ⟨a,b,hab⟩ : ∃ a b, C a b ≠ 0 := by
    by_contra hn
    apply hC
    ext a b
    simpa using (not_exists.mp (not_exists.mp hn a) b)
  have ha : IsAlgebraic ℚ (C a b) := ((hD a).mul (hD b)).mul (β.matrix_isAlgebraic _ _)
  refine ⟨(C a b)⁻¹,inv_ne_zero hab,ha.inv,?_⟩
  exact RealProjectiveSource.pivot_real hab (cap_projectively_real D hG β)

/-- Real control and the genuine common-real-frame property produce the cap
certificate; no prescribed zero pattern and no additional physical cap is assumed. -/
theorem exists_full_rank_real_cap (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) {G : Library}
    (hG : NativeProjectivelyReal D G)
    (h3 : ThreeWireControlExtension.RealControl (FramedPhysicalPairing.framedLie D G 3)) :
    ∃ β : Gadget G 2 0, (capMatrix β).det ≠ 0 ∧
      ∃ ν : ℂ, ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ ∀ a b,
        (ν * (D.entry a * D.entry b * capCoefficient β a b)).im = 0 := by
  obtain ⟨β,hβ⟩ := exists_full_rank_cap D h3
  exact ⟨β,hβ,cap_algebraic_real_normalization D hD hG β hβ⟩

end AmplitudeNorm.FullSixWireControlRecovery
