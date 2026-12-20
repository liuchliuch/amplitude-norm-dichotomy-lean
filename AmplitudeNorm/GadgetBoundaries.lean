import AmplitudeNorm.PhysicalModel

/-! Physical boundary fixing, using exactly the original circuit and deferring
all postselection to the final boundary. No new gate or trace is introduced. -/
namespace AmplitudeNorm

def emptyPorts (w : ℕ) : Fin 0 ↪ Fin w := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩

theorem fill_empty (w : ℕ) (b : Bits w) (z : Bits 0) : fillPorts (emptyPorts w) b z = b := by
  funext i
  apply fillPorts_off_port
  rintro ⟨j,_⟩
  exact Fin.elim0 j

noncomputable def Gadget.pinInput {G : Library} {m n : ℕ}
    (T : Gadget G m n) (x : Bits m) : Gadget G 0 n where
  width := T.width
  circuit := T.circuit
  inputPorts := emptyPorts T.width
  outputPorts := T.outputPorts
  initialBits := fillPorts T.inputPorts T.initialBits x
  finalBits := T.finalBits

noncomputable def Gadget.pinOutput {G : Library} {m n : ℕ}
    (T : Gadget G m n) (y : Bits n) : Gadget G m 0 where
  width := T.width
  circuit := T.circuit
  inputPorts := T.inputPorts
  outputPorts := emptyPorts T.width
  initialBits := T.initialBits
  finalBits := fillPorts T.outputPorts T.finalBits y

@[simp] theorem Gadget.pinInput_matrix {G : Library} {m n : ℕ}
    (T : Gadget G m n) (x : Bits m) (y : Bits n) (z : Bits 0) :
    (T.pinInput x).matrix y z = T.matrix y x := by
  simp [Gadget.pinInput, Gadget.matrix, fill_empty]

@[simp] theorem Gadget.pinOutput_matrix {G : Library} {m n : ℕ}
    (T : Gadget G m n) (x : Bits m) (y : Bits n) (z : Bits 0) :
    (T.pinOutput y).matrix z x = T.matrix y x := by
  simp [Gadget.pinOutput, Gadget.matrix, fill_empty]

@[simp] theorem Gadget.pinInput_length {G : Library} {m n : ℕ}
    (T : Gadget G m n) (x : Bits m) : (T.pinInput x).circuit.length = T.circuit.length := rfl

@[simp] theorem Gadget.pinOutput_length {G : Library} {m n : ℕ}
    (T : Gadget G m n) (y : Bits n) : (T.pinOutput y).circuit.length = T.circuit.length := rfl

/-- A genuine unary preparation with nonzero amplitudes on both basis states. -/
def Library.HasForwardCoherence (G : Library) : Prop :=
  ∃ T : Gadget G 0 1,
    T.matrix (fun _ => false) Fin.elim0 ≠ 0 ∧
    T.matrix (fun _ => true) Fin.elim0 ≠ 0

/-- Under no coherence, every column of every actual unary gadget has support
on at most one basis ray. This uses the physical input-pinning construction. -/
theorem Gadget.unary_column_zero {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 1 1) (x : Bits 1) :
    T.matrix (fun _ => false) x = 0 ∨ T.matrix (fun _ => true) x = 0 := by
  by_contra h
  push Not at h
  apply hG
  refine ⟨T.pinInput x, ?_, ?_⟩
  · simpa using h.1
  · simpa using h.2

/-- A nonsingular square matrix with at most one nonzero entry per column
has exactly one per row as well. The permutation is extracted from a nonzero
summand of the determinant, not assumed as extra structure. -/
theorem monomial_of_column_sparse {n : ℕ} (U : QMatrix n)
    (hdet : U.det ≠ 0)
    (hsparse : ∀ x y z, U y x ≠ 0 → U z x ≠ 0 → y = z) : IsMonomial U := by
  classical
  rw [Matrix.det_apply'] at hdet
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hprod : (∏ i, U (p i) i) ≠ 0 := (mul_ne_zero_iff.mp hp).2
  have hn : ∀ i, U (p i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  constructor
  · intro x
    exact ⟨p x, hn x, fun y hy => hsparse x y (p x) hy (hn x)⟩
  · intro y
    refine ⟨p.symm y, ?_, ?_⟩
    · simpa using hn (p.symm y)
    · intro x hx
      apply p.injective
      simpa using (hsparse x (p x) y (hn x) hx)

/-- No forward coherent preparation forces every invertible actual unary
gadget to be monomial. Ancilla count and circuit length are unrestricted. -/
theorem Gadget.monomial_of_no_coherence {G : Library}
    (hG : ¬ G.HasForwardCoherence) (T : Gadget G 1 1)
    (hdet : T.matrix.det ≠ 0) : IsMonomial T.matrix := by
  apply monomial_of_column_sparse T.matrix hdet
  intro x y z hy hz
  have hc := T.unary_column_zero hG x
  have hyz : y 0 = z 0 := by
    cases ey : y 0 <;> cases ez : z 0
    · rfl
    · have hyf : y = fun _ => false := funext (fun i => (congrArg y (Subsingleton.elim i 0)).trans ey)
      have hzt : z = fun _ => true := funext (fun i => (congrArg z (Subsingleton.elim i 0)).trans ez)
      rcases hc with hc | hc
      · exact False.elim (hy (by rw [hyf]; exact hc))
      · exact False.elim (hz (by rw [hzt]; exact hc))
    · have hyt : y = fun _ => true := funext (fun i => (congrArg y (Subsingleton.elim i 0)).trans ey)
      have hzf : z = fun _ => false := funext (fun i => (congrArg z (Subsingleton.elim i 0)).trans ez)
      rcases hc with hc | hc
      · exact False.elim (hz (by rw [hzf]; exact hc))
      · exact False.elim (hy (by rw [hyt]; exact hc))
    · rfl
  funext i
  exact (congrArg y (Subsingleton.elim i 0)).trans (hyz.trans (congrArg z (Subsingleton.elim 0 i)))

end AmplitudeNorm
