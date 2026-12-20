import AmplitudeNorm.CompactUnaryTwoByTwo

/-! Closure under orthogonal complements is derived by following the actual
computational postselection branches of the reversed state preparation. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem scalar_det_ne_zero (c : ℂ) (hc : c ≠ 0) :
    (c • (1 : QMatrix 1)).det ≠ 0 := by
  simp only [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hc

/-- The complementary physical branch at the first singular pin prepares a
nonzero vector in the kernel of the selected branch. -/
theorem first_singular_pin {G : Library} (hG : ¬ G.HasUnaryFilter) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1))
    (c : ℝ) (hc : 0 < c) (hT : (gramGadget T).matrix = (c : ℂ) • 1)
    (b : Bool) (hp : (gramGadget (pinFirst T b)).matrix.det = 0)
    (hn : (pinFirst T b).matrix ≠ 0) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 1,
      S.matrix ≠ 0 ∧ (pinFirst T b).matrix * S.matrix = 0 := by
  let P := gramGadget (pinFirst T b)
  let Q := gramGadget (pinFirst T (!b))
  have hs : P.matrix + Q.matrix = (c : ℂ) • 1 := (gram_pinFirst_complete_at T b).trans hT
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have hpn : P.matrix ≠ 0 := gramGadget_ne_zero _ hn
  have hqn : Q.matrix ≠ 0 := by
    intro hz
    have he : P.matrix = (c : ℂ) • 1 := by simpa only [hz, add_zero] using hs
    exact scalar_det_ne_zero _ hcn (he ▸ hp)
  have hqd : Q.matrix.det = 0 := by
    by_contra hd
    obtain ⟨d, hdpos, hde⟩ := dagger_positive_scalar hG Q (gramGadget_positive _) hd
    have hpe : P.matrix = ((c : ℂ) - (d : ℂ)) • 1 := by
      calc
        P.matrix = (c : ℂ) • 1 - Q.matrix := eq_sub_of_add_eq hs
        _ = _ := by rw [hde, sub_smul]
    have hz : (c : ℂ) - (d : ℂ) = 0 := by
      by_contra hnz
      exact scalar_det_ne_zero _ hnz (hpe ▸ hp)
    exact hpn (by rw [hpe, hz, zero_smul])
  have hpq : P.matrix * Q.matrix = 0 := singular_complements_mul_zero _ _ _ hcn hs hp hqd
  have htq : (pinFirst T b).matrix * Q.matrix = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero (pinFirst T b).matrix Q.matrix).mp
    simpa only [P, gramGadget_matrix] using hpq
  obtain ⟨y, x, hxy⟩ : ∃ y x, Q.matrix y x ≠ 0 := by
    by_contra h
    push Not at h
    apply hqn
    ext y x
    exact h y x
  refine ⟨Q.pinInput x, ?_, ?_⟩
  · intro hz
    exact hxy (by simpa using congrArg (fun A => A y Fin.elim0) hz)
  · ext y z
    have he := congrArg (fun A : Matrix (Bits n) (Bits 1) ℂ => A y x) htq
    simpa only [Matrix.mul_apply, Gadget.pinInput_matrix, Matrix.zero_apply] using he

/-- A one-row map cannot have a nonsingular two-dimensional Gram. -/
theorem zero_output_gram_det (T : Matrix (Bits 0) (Bits 1) ℂ) :
    (T.conjTranspose * T).det = 0 := by
  rw [unary_det]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique]
  ring

/-- Starting at any scalar isometry, every nonzero final computational row
has an actually preparable nonzero orthogonal unary vector. -/
theorem orthogonal_to_row {G : Library} (hG : ¬ G.HasUnaryFilter) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 n)
    (hT : ∃ c : ℝ, 0 < c ∧ (gramGadget T).matrix = (c : ℂ) • 1)
    (a : Bits n) (ha : ∃ x, T.matrix a x ≠ 0) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 1,
      S.matrix ≠ 0 ∧ ∑ x, T.matrix a x * S.matrix x Fin.elim0 = 0 := by
  induction n with
  | zero =>
    obtain ⟨c, hc, he⟩ := hT
    have hn : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
    have hd : (gramGadget T).matrix.det = 0 := by
      rw [gramGadget_matrix]
      exact zero_output_gram_det _
    exact (scalar_det_ne_zero _ hn (he ▸ hd)).elim
  | succ n ih =>
    let U := pinFirst T (a 0)
    let a' : Bits n := fun i => a i.succ
    have he (x : Bits 1) : U.matrix a' x = T.matrix a x := by
      rw [pinFirst_matrix]
      congr 1
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hu : ∃ x, U.matrix a' x ≠ 0 := by simpa only [he] using ha
    by_cases hd : (gramGadget U).matrix.det = 0
    · obtain ⟨c, hc, hTc⟩ := hT
      have hun : U.matrix ≠ 0 := by
        intro hz
        obtain ⟨x, hx⟩ := hu
        exact hx (by rw [hz]; rfl)
      obtain ⟨S, hSn, hker⟩ := first_singular_pin hG T c hc hTc (a 0) hd hun
      refine ⟨S, hSn, ?_⟩
      have hr := congrArg (fun A : Matrix (Bits n) (Bits 0) ℂ => A a' Fin.elim0) hker
      simpa only [Matrix.mul_apply, ← he, Matrix.zero_apply] using hr
    · have hs : ∃ c : ℝ, 0 < c ∧ (gramGadget U).matrix = (c : ℂ) • 1 := by
        simpa only [gramGadget_matrix] using gramGadget_scalar hG U hd
      obtain ⟨S, hSn, horth⟩ := ih U hs a' hu
      exact ⟨S, hSn, by simpa only [he] using horth⟩

/-- Undo the unitary preparation while retaining every output before its pins.
The input is the state's single output wire; all other inputs are its final
computational pins. This is an actual isometry over the dagger library. -/
def reverseOpen {G : Library} (S : Gadget (DaggerLibrary.library G) 0 1) :
    Gadget (DaggerLibrary.library G) 1 S.width where
  width := S.width
  circuit := DaggerLibrary.daggerCircuit S.circuit
  inputPorts := S.outputPorts
  outputPorts := Function.Embedding.refl _
  initialBits := S.finalBits
  finalBits := S.initialBits

theorem reverseOpen_matrix {G : Library} (S : Gadget (DaggerLibrary.library G) 0 1)
    (y : Bits S.width) (x : Bits 1) :
    (reverseOpen S).matrix y x =
      star (S.circuit.eval (fillPorts S.outputPorts S.finalBits x) y) := by
  change (DaggerLibrary.daggerCircuit S.circuit).eval
    (fillPorts (Function.Embedding.refl _) S.initialBits y)
    (fillPorts S.outputPorts S.finalBits x) = _
  rw [GadgetNetwork.fill_identity, DaggerLibrary.daggerCircuit_eval]
  rfl

theorem reverseOpen_gram {G : Library} (S : Gadget (DaggerLibrary.library G) 0 1) :
    (gramGadget (reverseOpen S)).matrix = 1 := by
  classical
  rw [gramGadget_matrix]
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reverseOpen_matrix, star_star]
  have he := congrArg (fun A : QMatrix S.width =>
    A (fillPorts S.outputPorts S.finalBits y) (fillPorts S.outputPorts S.finalBits x))
    (CircuitUnitarity.circuit_right_unitary S.circuit)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at he
  rw [he]
  have hinj : Function.Injective (fillPorts S.outputPorts S.finalBits) := by
    intro a b h
    funext i
    simpa only [fillPorts_on_port] using congrFun h (S.outputPorts i)
  simp only [Matrix.one_apply, hinj.eq_iff]

theorem reverseOpen_final_row {G : Library} (S : Gadget (DaggerLibrary.library G) 0 1)
    (x : Bits 1) :
    (reverseOpen S).matrix S.initialBits x = star (S.matrix x Fin.elim0) := by
  rw [reverseOpen_matrix]
  congr 1

/-- Orthogonal-complement preparability from the original no-filter hypothesis.
The output is a genuine finite state gadget over Γ. No trace, linear-combination,
or inverse constructor is used, and no complement resource is assumed. -/
theorem exists_orthogonal_state {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 1) (hS : S.matrix ≠ 0) :
    ∃ R : Gadget (DaggerLibrary.library G) 0 1,
      R.matrix ≠ 0 ∧ ∑ x, star (S.matrix x Fin.elim0) * R.matrix x Fin.elim0 = 0 := by
  have hrow : ∃ x, (reverseOpen S).matrix S.initialBits x ≠ 0 := by
    have hs : ∃ x, S.matrix x Fin.elim0 ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hS
      ext x z
      have hz : z = Fin.elim0 := Subsingleton.elim _ _
      simpa only [hz, Matrix.zero_apply] using hn x
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, by simpa only [reverseOpen_final_row, star_ne_zero] using hx⟩
  have hg : ∃ c : ℝ, 0 < c ∧ (gramGadget (reverseOpen S)).matrix = (c : ℂ) • 1 :=
    ⟨1, zero_lt_one, by simpa using reverseOpen_gram S⟩
  obtain ⟨R, hR, horth⟩ := orthogonal_to_row hG (reverseOpen S) hg S.initialBits hrow
  exact ⟨R, hR, by simpa only [reverseOpen_final_row] using horth⟩

end AmplitudeNorm.CompactUnary
