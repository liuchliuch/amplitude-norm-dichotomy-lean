import AmplitudeNorm.CompactRecoveryTensor

/-! Both factors of a pure actual marginal are themselves actual
computational projections, up to the explicit nonzero pivot scalar. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor

/-- Pin the first n outputs and retain the last output. -/
def pinPrefix {G : Library} : (n : ℕ) → Gadget G 0 (n+1) → Bits n → Gadget G 0 1
  | 0, S, _ => S
  | n+1, S, x => pinPrefix n (pinFirst S (x 0)) (Fin.tail x)

theorem pinPrefix_matrix {G : Library} (n : ℕ) (S : Gadget G 0 (n+1))
    (x : Bits n) (b : Bits 1) :
    (pinPrefix n S x).matrix b Fin.elim0 = S.matrix (join x b) Fin.elim0 := by
  induction n with
  | zero => simp [pinPrefix]
  | succ n ih =>
    rw [pinPrefix, ih, pinFirst_matrix]
    congr 1
    rw [← Fin.cons_self_tail x]
    simp only [join, Fin.cons_zero, Fin.tail_cons, Fin.append_cons]
    rfl

theorem last_slice_matrix {G : Library} {n : ℕ} (S : Gadget G 0 (n+1))
    (b : Bits 1) (x : Bits n) :
    (pinFirst (rotateGadget S) (b 0)).matrix x Fin.elim0 = S.matrix (join x b) Fin.elim0 := by
  rw [actual_slice_matrix, headSlice_rotateState]
  simp only [join, Fin.append_right_eq_snoc]

/-- Actual pure-marginal factorization with explicit computational gadgets.
All arities and the single global scalar are retained. -/
theorem actual_pure_factors {G : Library} {n : ℕ} (S : Gadget G 0 (n+1))
    (hr : (marginalMatrix (fun y => S.matrix y Fin.elim0)).rank = 1) :
    ∃ (U : Gadget G 0 1) (V : Gadget G 0 n) (c : ℂ), c ≠ 0 ∧
      U.matrix ≠ 0 ∧ V.matrix ≠ 0 ∧
      ∀ x b, S.matrix (join x b) Fin.elim0 = c * U.matrix b Fin.elim0 * V.matrix x Fin.elim0 := by
  obtain ⟨b₀,x₀,hp,he⟩ := pure_marginal_pivot (fun y => S.matrix y Fin.elim0) hr
  let U := pinPrefix n S x₀
  let V := pinFirst (rotateGadget S) (b₀ 0)
  refine ⟨U,V,(S.matrix (join x₀ b₀) Fin.elim0)⁻¹, inv_ne_zero hp, ?_, ?_, ?_⟩
  · intro hz
    apply hp
    have h := pinPrefix_matrix n S x₀ b₀
    change U.matrix b₀ Fin.elim0 = _ at h
    simpa only [hz, Matrix.zero_apply] using h.symm
  · intro hz
    apply hp
    have h := last_slice_matrix S b₀ x₀
    change V.matrix x₀ Fin.elim0 = _ at h
    simpa only [hz, Matrix.zero_apply] using h.symm
  · intro x b
    rw [show U.matrix b Fin.elim0 = _ from pinPrefix_matrix n S x₀ b,
      show V.matrix x Fin.elim0 = _ from last_slice_matrix S b₀ x, he x b]
    ring

end AmplitudeNorm.CompactRecovery
