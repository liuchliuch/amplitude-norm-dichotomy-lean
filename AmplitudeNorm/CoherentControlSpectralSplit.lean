import AmplitudeNorm.CoherentControlReversible

/-! Simultaneous spectral coordinates for two positive definite measurement
outcomes. Their sum is used as an operator identity, not as a physical gate. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Whitening a positive definite matrix with its inverse square root. -/
theorem exists_whitening (P : QMatrix 1) (hP : P.PosDef) :
    ∃ C : QMatrix 1, C.conjTranspose = C ∧ IsUnit C ∧
      C * C = P⁻¹ ∧ C * P * C = 1 := by
  let C := CFC.sqrt P⁻¹
  have hCpos : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P⁻¹)
  have hCunit : IsUnit C := (CFC.isUnit_sqrt_iff P⁻¹ hP.inv.posSemidef.nonneg).mpr hP.inv.isUnit
  have hCC : C * C = P⁻¹ := CFC.sqrt_mul_sqrt_self P⁻¹ hP.inv.posSemidef.nonneg
  have hmul : (P * C) * C = 1 := by
    rw [Matrix.mul_assoc, hCC]
    exact Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  refine ⟨C, hCpos.isHermitian.eq, hCunit, hCC, ?_⟩
  simpa only [Matrix.mul_assoc] using (mul_eq_one_comm.mp hmul)

/-- The relative operator P⁻¹ A of positive definite complementary Grams has
one fixed similarity frame with both eigenvalues strictly between zero and one.
The statement is purely algebraic and does not posit availability of the frame. -/
theorem positive_split_similarity (A B : QMatrix 1) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ W V : QMatrix 1, ∃ d : Bits 1 → ℝ,
      W * V = 1 ∧ V * W = 1 ∧
      (∀ i, 0 < d i ∧ d i < 1) ∧
      (A + B)⁻¹ * A = W * Matrix.diagonal (fun i => (d i : ℂ)) * V ∧
      (A + B)⁻¹ * B = W * Matrix.diagonal (fun i => ((1 - d i : ℝ) : ℂ)) * V := by
  let P := A + B
  have hP : P.PosDef := hA.add hB
  obtain ⟨C, hCherm, hCunit, hCC, hwhite⟩ := exists_whitening P hP
  have hCd : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCd
  have hinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCd
  let H := C * A * C
  let K := C * B * C
  have hH : H.PosDef := by
    simpa only [hCherm] using hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCunit)
  have hK : K.PosDef := by
    simpa only [hCherm] using hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCunit)
  have hHK : H + K = 1 := by
    change C * A * C + C * B * C = 1
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    exact hwhite
  have hKexpr : K = 1 - H := eq_sub_of_add_eq' hHK
  let U := hH.isHermitian.eigenvectorUnitary
  let d := hH.isHermitian.eigenvalues
  have hUleft : (U : QMatrix 1).conjTranspose * U = 1 := Unitary.coe_star_mul_self U
  have hUright : (U : QMatrix 1) * (U : QMatrix 1).conjTranspose = 1 := Unitary.coe_mul_star_self U
  have hHdiag : (U : QMatrix 1).conjTranspose * H * U = Matrix.diagonal (fun i => (d i : ℂ)) := by
    have hs := hH.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply] at hs
    convert hs using 1
    congr 1
  have hKdiag : (U : QMatrix 1).conjTranspose * K * U =
      Matrix.diagonal (fun i => ((1 - d i : ℝ) : ℂ)) := by
    rw [hKexpr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUleft, hHdiag]
    ext y x
    by_cases h : y = x <;> simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_sub, h]
  have hKdpos : ((U : QMatrix 1).conjTranspose * K * U).PosDef :=
    hK.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U)))
  have hd (i : Bits 1) : 0 < d i ∧ d i < 1 := by
    refine ⟨hH.eigenvalues_pos i, ?_⟩
    have hp := hKdpos.diag_pos (i := i)
    rw [hKdiag, Matrix.diagonal_apply_eq] at hp
    have hr : 0 < 1 - d i := by exact_mod_cast hp
    linarith
  let W := C * (U : QMatrix 1)
  let V := (U : QMatrix 1).conjTranspose * C⁻¹
  have hWV : W * V = 1 := by
    change C * (U : QMatrix 1) * ((U : QMatrix 1).conjTranspose * C⁻¹) = 1
    calc
      _ = C * ((U : QMatrix 1) * (U : QMatrix 1).conjTranspose) * C⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUright, Matrix.mul_one, hCinv]
  have hVW : V * W = 1 := by
    change (U : QMatrix 1).conjTranspose * C⁻¹ * (C * (U : QMatrix 1)) = 1
    calc
      _ = (U : QMatrix 1).conjTranspose * (C⁻¹ * C) * (U : QMatrix 1) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinvC, Matrix.mul_one, hUleft]
  have reconstruct (M : QMatrix 1) (D : QMatrix 1)
      (hD : (U : QMatrix 1).conjTranspose * (C * M * C) * U = D) :
      P⁻¹ * M = W * D * V := by
    rw [← hD]
    change P⁻¹ * M = (C * (U : QMatrix 1)) *
      ((U : QMatrix 1).conjTranspose * (C * M * C) * (U : QMatrix 1)) *
      ((U : QMatrix 1).conjTranspose * C⁻¹)
    calc
      _ = C * (C * M * C) * C⁻¹ := by rw [← hCC]; simp only [Matrix.mul_assoc, hCinv, Matrix.mul_one]
      _ = _ := by
        have he := similarity_mul (U : QMatrix 1).conjTranspose (U : QMatrix 1) (C * M * C) 1 hUright
        simp only [Matrix.mul_one, hUleft] at he
        calc
          _ = C * ((U : QMatrix 1) * (U : QMatrix 1).conjTranspose) *
              (C * M * C) * ((U : QMatrix 1) * (U : QMatrix 1).conjTranspose) * C⁻¹ := by
            rw [hUright]; simp only [Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
  exact ⟨W, V, d, hWV, hVW, hd, reconstruct A _ hHdiag, reconstruct B _ hKdiag⟩

/-- Both positive children inherit inverse availability from their parent.
Only membership of the parent inverse and of the two children is assumed;
the inverse construction is the proved positive-word closure argument. -/
theorem positive_children_inverse_mem (S : Submonoid (QMatrix 1))
    (hS : IsClosed (S : Set (QMatrix 1)))
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S)
    (A B : QMatrix 1) (hA : A.PosDef) (hB : B.PosDef)
    (haS : A ∈ S) (hbS : B ∈ S) (hpS : (A + B)⁻¹ ∈ S) :
    A⁻¹ ∈ S ∧ B⁻¹ ∈ S := by
  obtain ⟨W, V, d, hWV, hVW, hd, heA, heB⟩ := positive_split_similarity A B hA hB
  let a := d (fun _ => false)
  let b := d (fun _ => true)
  have hdcoord (x : Bits 1) : d x = if x 0 then b else a := by
    have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
    cases h : x 0
    · have he : x = fun _ => false := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
      rw [he]
      rfl
    · have he : x = fun _ => true := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
      rw [he]
      rfl
  have heA' : (A + B)⁻¹ * A =
      W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * V := by
    simpa only [hdcoord] using heA
  have heB' : (A + B)⁻¹ * B =
      W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then 1-b else 1-a : ℝ) : ℂ)) * V := by
    rw [heB]
    congr 3
    funext x
    rw [hdcoord]
    cases x 0 <;> rfl
  have hEA := S.mul_mem hpS haS
  have hEB := S.mul_mem hpS hbS
  rw [heA'] at hEA
  rw [heB'] at hEB
  obtain ⟨hAi, hBi⟩ := complementary_diagonal_inverses S hS hscale W V hWV hVW a b
    (hd _).1 (hd _).1 (hd _).2 (hd _).2 hEA hEB
  rw [← heA'] at hAi
  rw [← heB'] at hBi
  have hP : (A + B).PosDef := hA.add hB
  have hinverse (M : QMatrix 1) (hm : M.PosDef) :
      M⁻¹ = ((A + B)⁻¹ * M)⁻¹ * (A + B)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hP.inv.isUnit.mul hm.isUnit))
  exact ⟨by rw [hinverse A hA]; exact S.mul_mem hAi hpS,
    by rw [hinverse B hB]; exact S.mul_mem hBi hpS⟩

end AmplitudeNorm.CoherentControl
