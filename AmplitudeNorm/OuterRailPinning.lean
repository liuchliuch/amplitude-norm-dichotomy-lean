import AmplitudeNorm.PhysicalTensorFlows

namespace AmplitudeNorm.OuterRailPinning
open CircuitTensor GadgetTensor PhysicalBoundaryFlows

/-- The first and last wire, with all shared wires retained privately between them. -/
def outerPorts (n : ℕ) : Fin 2 ↪ Fin (1+(n+1)) where
  toFun := ![0,Fin.last (1+n)]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · have hv := congrArg Fin.val h; simp at hv <;> omega
    · have hv := congrArg Fin.val h; simp at hv <;> omega
    · rfl

@[simp] theorem outerPorts_zero (n : ℕ) : outerPorts n 0 = 0 := rfl
@[simp] theorem outerPorts_one (n : ℕ) : outerPorts n 1 = Fin.last (1+n) := rfl

theorem middle_not_outer {n : ℕ} (j : Fin n) :
    right 1 (n+1) (left n 1 j) ∉ Set.range (outerPorts n) := by
  rintro ⟨i,hi⟩
  fin_cases i <;> have hv := congrArg Fin.val hi <;> simp [left,right] at hv <;> omega

theorem right_right_last (n : ℕ) : right 1 (n+1) (right n 1 0) = Fin.last (1+n) := by
  apply Fin.ext
  simp [right]

noncomputable def sharedBase {n : ℕ} (b : Bits n) : Bits (1+(n+1)) :=
  join (fun _ => false) (join b (fun _ => false))

theorem fill_outer {n : ℕ} (b : Bits n) (z : Bits 2) :
    fillPorts (outerPorts n) (sharedBase b) z =
      join (fun _ => z 0) (join b (fun _ => z 1)) := by
  apply bits_ext
  · funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp only [join_left,Function.comp_apply]
    exact fillPorts_on_port (outerPorts n) (sharedBase b) z 0
  · apply bits_ext
    · funext i
      simp only [join_right,join_left,Function.comp_apply]
      rw [fillPorts_off_port _ _ _ _ (middle_not_outer i)]
      simp [sharedBase,join,right,left]
    · funext i
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      simp only [join_right,Function.comp_apply,right_right_last]
      simpa [join,right] using fillPorts_on_port (outerPorts n) (sharedBase b) z 1

/-- Exact computational pinning extracts the selected shared diagonal coefficient. -/
theorem pin_outer_tensor {n : ℕ} (A B : QMatrix 1) (D : QMatrix n) (b : Bits n) :
    pinMatrix (outerPorts n) (sharedBase b) (matrixTensor A (matrixTensor D B)) =
      (D b b) • matrixTensor A B := by
  ext y x
  simp only [pinMatrix,fill_outer,matrixTensor,join_left,join_right,Matrix.smul_apply,smul_eq_mul]
  have hy0 : (fun _ : Fin 1 => y 0) = y ∘ left 1 1 := by
    funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
  have hy1 : (fun _ : Fin 1 => y 1) = y ∘ right 1 1 := by
    funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
  have hx0 : (fun _ : Fin 1 => x 0) = x ∘ left 1 1 := by
    funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
  have hx1 : (fun _ : Fin 1 => x 1) = x ∘ right 1 1 := by
    funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
  rw [hy0,hy1,hx0,hx1]
  ring

end AmplitudeNorm.OuterRailPinning
