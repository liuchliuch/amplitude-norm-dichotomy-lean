import AmplitudeNorm.StabilizerElimination

/-! Exact support and relative phase from the explicit phase-aware elimination.
A known nonzero anchor is retained, so this is an amplitude identity, not merely
a probability calculation. -/
noncomputable section
namespace AmplitudeNorm.StabilizerAmplitudeRatio
open CliffordTableau CliffordInitialTableau PauliCentralizer PauliAlgebra
open StabilizerElimination StabilizerRowOperations StabilizerTableauProjector
variable {n : ℕ}

def Respects (f : Bits n → Bits n) (A : QMatrix n) : Prop :=
  ∀ y x, f y ≠ f x → A y x = 0

theorem respects_one (f : Bits n → Bits n) : Respects f (1 : QMatrix n) := by
  classical
  intro y x h
  have he : y ≠ x := fun hxy => h (congrArg f hxy)
  simp [Matrix.one_apply,he]

theorem respects_add (f : Bits n → Bits n) (A B : QMatrix n)
    (hA : Respects f A) (hB : Respects f B) : Respects f (A+B) := by
  intro y x h
  simp [Matrix.add_apply,hA y x h,hB y x h]

theorem respects_mul (f : Bits n → Bits n) (A B : QMatrix n)
    (hA : Respects f A) (hB : Respects f B) : Respects f (A*B) := by
  classical
  intro y x h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases he : f y = f z
  · have hn : f z ≠ f x := fun hx => h (he.trans hx)
    rw [hB z x hn,mul_zero]
  · rw [hA y z he,zero_mul]

theorem respects_prod (f : Bits n → Bits n) (As : List (QMatrix n))
    (h : ∀ A ∈ As, Respects f A) : Respects f As.prod := by
  induction As with
  | nil => exact respects_one f
  | cons A As ih =>
    exact respects_mul f A As.prod (h A (by simp))
      (ih (fun B hB => h B (by simp [hB])))

theorem respects_label (bs : Basis n) (q : Label n)
    (hq : reduceBits bs q.1 = zeroBits) : Respects (reduceBits bs) (matrix q) := by
  classical
  intro y x h
  have hn : y ≠ xorBits q.1 x := by
    intro he
    apply h
    rw [he,reduceBits_xor,hq,xor_zero_left]
  change Complex.I ^ q.2.2.val * sign q.2.1 x * (if y = xorBits q.1 x then 1 else 0) = 0
  rw [ite_eq_right hn,mul_zero]

theorem respects_tableau (qs : List (Label n)) :
    Respects (reduceBits (build qs)) ((qs.map (fun q => (1 : QMatrix n) + matrix q)).prod) := by
  apply respects_prod
  intro A hA
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hA
  exact respects_add _ _ _ (respects_one _) (respects_label _ q (build_kills qs q hq))

/-- Completeness of the tableau forces every supported pair to lie in the
translation space found by the actual elimination algorithm. -/
theorem supported_difference_reduces_zero (qs : List (Label n)) (v : Bits n → ℂ) (c : ℂ)
    (hc : c ≠ 0)
    (hp : ∀ y z, ((qs.map (fun q => (1 : QMatrix n) + matrix q)).prod) y z =
      c * (v y * star (v z))) (y z : Bits n) (hy : v y ≠ 0) (hz : v z ≠ 0) :
    reduceBits (build qs) (xorBits y z) = zeroBits := by
  have he : reduceBits (build qs) y = reduceBits (build qs) z := by
    by_contra hn
    have hzero := respects_tableau qs y z hn
    rw [hp] at hzero
    exact (mul_ne_zero hc (mul_ne_zero hy (star_ne_zero.mpr hz))) hzero
  rw [reduceBits_xor,he,StabilizerElimination.xor_self]

def queryLabel (y z : Bits n) : Label n := (xorBits y z,zeroBits,0)

def phaseExponent (w : Label n) (z : Bits n) : Fin 4 :=
  ⟨(w.2.2.val + 2 * dotCount w.2.1 z) % 4, Nat.mod_lt _ (by decide)⟩

theorem phaseExponent_value (w : Label n) (z : Bits n) :
    Complex.I ^ (phaseExponent w z).val = Complex.I ^ w.2.2.val * sign w.2.1 z := by
  rw [sign_dotCount,← pow_add]
  exact (pow_eq_pow_mod _ I_four).symm

def relativePhase (bs : Basis n) (y z : Bits n) : ℂ :=
  if reduceBits bs (xorBits y z) = zeroBits then
    Complex.I ^ (phaseExponent (witness bs (queryLabel y z)) z).val else 0

theorem relativePhase_success (bs : Basis n) (v : Bits n → ℂ)
    (hb : ∀ p ∈ bs, (matrix p.2).mulVec v = v) (y z : Bits n)
    (hr : reduceBits bs (xorBits y z) = zeroBits) :
    v y = relativePhase bs y z * v z := by
  let w := witness bs (queryLabel y z)
  have ht : w.1 = xorBits y z := witness_translation bs (queryLabel y z) hr
  have hs : (matrix w).mulVec v = v := witness_stabilizes bs v hb (queryLabel y z)
  have ha := fixed_state_amplitude w.1 w.2.1 w.2.2 v hs z
  have he : xorBits w.1 z = y := by
    rw [ht]
    funext i
    cases hy : y i <;> cases hz : z i <;> simp [xorBits,hy,hz]
  rw [he] at ha
  simpa only [relativePhase,ite_eq_left hr,phaseExponent_value] using ha

/-- Exact zero-or-fourth-root amplitude ratios, proved from the computed basis. -/
theorem relativePhase_correct (qs : List (Label n)) (v : Bits n → ℂ) (c : ℂ)
    (hc : c ≠ 0)
    (hs : ∀ q ∈ qs, (matrix q).mulVec v = v)
    (hp : ∀ y z, ((qs.map (fun q => (1 : QMatrix n) + matrix q)).prod) y z =
      c * (v y * star (v z))) (z : Bits n) (hz : v z ≠ 0) (y : Bits n) :
    v y = relativePhase (build qs) y z * v z := by
  by_cases hr : reduceBits (build qs) (xorBits y z) = zeroBits
  · exact relativePhase_success (build qs) v (build_stabilizes qs v hs) y z hr
  · have hy : v y = 0 := by
      by_contra h
      exact hr (supported_difference_reduces_zero qs v c hc hp y z h hz)
    rw [relativePhase,ite_eq_right hr,zero_mul,hy]

def circuitRows (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))
    {n : ℕ} (C : Circuit G n) (x : Bits n) : List (Label n) :=
  List.ofFn (outputLabel G D hD C x)

/-- The exact relative amplitude of the original framed circuit, with no
Gaussian-elimination or amplitude-simulation hypothesis. -/
theorem circuit_relativePhase (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))
    {n : ℕ} (C : Circuit G n) (x z y : Bits n) (hz : C.frameEval D z x ≠ 0) :
    C.frameEval D y x = relativePhase (build (circuitRows G D hD C x)) y z * C.frameEval D z x := by
  apply relativePhase_correct (circuitRows G D hD C x) (fun y => C.frameEval D y x) ((2 : ℂ)^n)
    (pow_ne_zero _ (by norm_num))
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact outputLabel_stabilizes G D hD C x i
  · intro y z
    simpa only [circuitRows,List.map_ofFn,Function.comp_def] using tableau_projector_entry G D hD C x y z
  · exact hz

end AmplitudeNorm.StabilizerAmplitudeRatio
