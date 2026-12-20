import AmplitudeNorm.PhysicalPairingFrame

namespace AmplitudeNorm.PairingMatrixAlgebra
open CircuitTensor GadgetTensor SharedRailBracket PhysicalPairingResource PhysicalHopping

noncomputable def pairing (v : Bool) : QMatrix 2 := matrixTensor (unaryRaise v) (unaryRaise v)

theorem matrixTensor_single {m n : ℕ} (i j : Bits m) (k l : Bits n) (a b : ℂ) :
    matrixTensor (Matrix.single i j a) (Matrix.single k l b) =
      Matrix.single (join i k) (join j l) (a*b) := by
  classical
  ext y x
  have hy : join i k = y ↔ i=y ∘ left m n ∧ k=y ∘ right m n := by
    constructor
    · intro h; subst y; simp
    · rintro ⟨rfl,rfl⟩; exact join_split y
  have hx : join j l = x ↔ j=x ∘ left m n ∧ l=x ∘ right m n := by
    constructor
    · intro h; subst x; simp
    · rintro ⟨rfl,rfl⟩; exact join_split x
  simp only [matrixTensor,Matrix.single,Matrix.of_apply,hy,hx]
  split_ifs <;> simp_all

theorem conjugate_single (D : DiagonalUnaryFrame) {n : ℕ} (i j : Bits n) (a : ℂ) :
    D.conjugate (Matrix.single i j a) =
      Matrix.single i j (star (D.tensorEntry i)*a*D.tensorEntry j) := by
  classical
  ext y x
  simp only [DiagonalUnaryFrame.conjugate,Matrix.single,Matrix.of_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h; rfl
  · simp

@[simp] theorem join_two_zero (a b : Bool) : join (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) 0 = a := rfl
@[simp] theorem join_two_one (a b : Bool) : join (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) 1 = b := rfl

theorem hopping_frame_fixed (D : DiagonalUnaryFrame) (v : Bool) :
    D.conjugate (hopping v) = hopping v := by
  rw [hopping,unaryRaise,unaryRaise,matrixTensor_single,conjugate_single]
  congr 1
  simp only [DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_two,join_two_zero,join_two_one,Bool.not_not]
  have hv := D.unit_modulus v
  have hn := D.unit_modulus (!v)
  have h1 : star (D.entry v) * D.entry v = 1 := by
    simpa only [Complex.star_def,hv,one_pow,Complex.ofReal_one] using Complex.conj_mul' (D.entry v)
  have h2 : star (D.entry (!v)) * D.entry (!v) = 1 := by
    simpa only [Complex.star_def,hn,one_pow,Complex.ofReal_one] using Complex.conj_mul' (D.entry (!v))
  simp only [star_mul,mul_one]
  calc
    _ = (star (D.entry v)*D.entry v)*(star (D.entry (!v))*D.entry (!v)) := by ring
    _ = 1 := by rw [h1,h2,mul_one]

theorem pairing_frame (D : DiagonalUnaryFrame) (v : Bool) :
    D.conjugate (pairing v) =
      (star (D.entry v)*D.entry (!v))^2 • pairing v := by
  rw [pairing,unaryRaise,matrixTensor_single,conjugate_single,Matrix.smul_single]
  congr 1
  simp only [DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_two,join_two_zero,join_two_one,Bool.not_not,star_mul,
    smul_eq_mul]
  ring

noncomputable def antiUnit (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) : (QMatrix 1)ˣ where
  val := anti p q
  inv := (p*q)⁻¹ • anti p q
  val_inv := by
    rw [Matrix.mul_smul,anti_square,smul_smul,inv_mul_cancel₀ (mul_ne_zero hp hq),one_smul]
  inv_val := by
    rw [Matrix.smul_mul,anti_square,smul_smul,inv_mul_cancel₀ (mul_ne_zero hp hq),one_smul]

private theorem univ_one : (Finset.univ : Finset (Bits 1)) = {fun _ => false,fun _ => true} := by decide

theorem anti_conjugate_raise (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (v : Bool) :
    anti p q * unaryRaise v * ((p*q)⁻¹ • anti p q) =
      (if v then p/q else q/p) • unaryRaise (!v) := by
  classical
  ext y x
  simp only [Matrix.mul_apply,univ_one]
  have hx : x = fun _ => x 0 := by funext i; exact congrArg x (Subsingleton.elim _ _)
  have hy : y = fun _ => y 0 := by funext i; exact congrArg y (Subsingleton.elim _ _)
  conv_lhs => rw [hx,hy]
  conv_rhs => rw [hx,hy]
  cases v <;> cases hxx : x 0 <;> cases hyy : y 0 <;>
    simp [anti,unaryRaise,Matrix.single,funext_iff,hxx,hyy,smul_eq_mul] <;> field_simp

/-- The scalar is intrinsic to the actual antidiagonal conjugation. -/
theorem anti_conjugate_hopping (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (v : Bool) :
    matrixTensor (anti p q) (1 : QMatrix 1) * hopping v *
      matrixTensor ((p*q)⁻¹ • anti p q) (1 : QMatrix 1) =
        (if v then p/q else q/p) • pairing (!v) := by
  rw [hopping,matrixTensor_mul,matrixTensor_mul,Matrix.one_mul,Matrix.mul_one,
    anti_conjugate_raise p q hp hq v]
  ext y x
  simp [pairing,matrixTensor,smul_eq_mul,mul_assoc]

end AmplitudeNorm.PairingMatrixAlgebra
