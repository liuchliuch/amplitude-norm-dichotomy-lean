import AmplitudeNorm.CompactGHZClassification
import AmplitudeNorm.CompactUnaryActualTernary

/-! Exact coordinate transport between actual three-output gadgets and the
ordinary three-qubit GHZ theorem. No output is converted into an input. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ
open CircuitTensor CompactUnary
open scoped ComplexOrder

/-- The actual gadget's three output coefficients, indexed by `Fin 2`. -/
def actualTensor {G : Library} (S : Gadget G 0 3) : ThreeTensor :=
  fun i j k => stateTernaryCoefficients S (finTwoEquiv i) (finTwoEquiv j) (finTwoEquiv k)

/-- The actual marginal on a selected port, expressed in `Fin 2` coordinates. -/
def actualMarginal {G : Library} (S : Gadget G 0 3) (p : Fin 3) : QubitMatrix :=
  (marginalMatrix (fun y => S.matrix (y ∘ Equiv.swap p (Fin.last 2)) Fin.elim0)).submatrix
    unaryFin unaryFin

def tripleBits (a b c : Bool) : Bits 3 :=
  join (retainedBits a b ∘ finTwoEquiv) (fun _ : Fin 1 => c)

theorem tripleBits_join (a b c : Bool) :
    join (join (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) (fun _ : Fin 1 => c) =
      tripleBits a b c := by
  ext i
  fin_cases i <;> rfl

theorem tripleBits_swap_first (a b c : Bool) :
    tripleBits a b c ∘ Equiv.swap (0 : Fin 3) (Fin.last 2) = tripleBits c b a := by
  ext i
  fin_cases i <;> simp [tripleBits, join, finTwoEquiv, Equiv.swap_apply_def] <;> rfl

theorem tripleBits_swap_second (a b c : Bool) :
    tripleBits a b c ∘ Equiv.swap (1 : Fin 3) (Fin.last 2) = tripleBits a c b := by
  ext i
  fin_cases i <;> simp [tripleBits, join, finTwoEquiv, Equiv.swap_apply_def] <;> rfl

theorem join_pair_swap_first (a b c : Bool) :
    (join (retainedBits a b ∘ finTwoEquiv) (fun _ : Fin 1 => c)) ∘
      Equiv.swap (0 : Fin 3) (Fin.last 2) =
    join (retainedBits c b ∘ finTwoEquiv) (fun _ : Fin 1 => a) := tripleBits_swap_first a b c

theorem join_pair_swap_second (a b c : Bool) :
    (join (retainedBits a b ∘ finTwoEquiv) (fun _ : Fin 1 => c)) ∘
      Equiv.swap (1 : Fin 3) (Fin.last 2) =
    join (retainedBits a c ∘ finTwoEquiv) (fun _ : Fin 1 => b) := tripleBits_swap_second a b c

theorem actualMarginal_first {G : Library} (S : Gadget G 0 3) :
    actualMarginal S 0 = firstMarginal (actualTensor S) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [actualMarginal, Matrix.submatrix_apply, marginalMatrix, unaryFin,
      Equiv.trans_apply, unaryBits, Equiv.coe_fn_mk]
  all_goals
    rw [sum_bits_join (n := 1) (m := 1)]
    simp only [unary_sum, join_pair_bits, join_pair_swap_first]
    simp [firstMarginal, actualTensor, stateTernaryCoefficients,
      Fin.sum_univ_two, finTwoEquiv]
    try ring

theorem actualMarginal_second {G : Library} (S : Gadget G 0 3) :
    actualMarginal S 1 = secondMarginal (actualTensor S) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [actualMarginal, Matrix.submatrix_apply, marginalMatrix, unaryFin,
      Equiv.trans_apply, unaryBits, Equiv.coe_fn_mk]
  all_goals
    rw [sum_bits_join (n := 1) (m := 1)]
    simp only [unary_sum, join_pair_bits, join_pair_swap_second]
    simp [secondMarginal, actualTensor, stateTernaryCoefficients,
      Fin.sum_univ_two, finTwoEquiv]
    try ring

theorem actualMarginal_third {G : Library} (S : Gadget G 0 3) :
    actualMarginal S 2 = thirdMarginal (actualTensor S) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [actualMarginal, Matrix.submatrix_apply, marginalMatrix, unaryFin,
      Equiv.trans_apply, unaryBits, Equiv.coe_fn_mk]
  all_goals
    rw [sum_bits_join (n := 1) (m := 1)]
    simp only [unary_sum, tripleBits_join]
    simp [thirdMarginal, actualTensor, stateTernaryCoefficients, tripleBits,
      Fin.sum_univ_two, finTwoEquiv]
    try ring

theorem firstMarginal_actual_rank {G : Library} (S : Gadget G 0 3) :
    (firstMarginal (actualTensor S)).rank = (firstFlatten (stateTernaryCoefficients S)).rank := by
  have he : firstMarginal (actualTensor S) =
      ((firstFlatten (stateTernaryCoefficients S)) *
        (firstFlatten (stateTernaryCoefficients S)).conjTranspose).submatrix finTwoEquiv finTwoEquiv := by
    ext i l
    simp [firstMarginal, actualTensor, firstFlatten, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.submatrix_apply, finTwoEquiv]
    ring
  rw [he, Matrix.rank_submatrix, Matrix.rank_self_mul_conjTranspose]

theorem secondMarginal_actual_rank {G : Library} (S : Gadget G 0 3) :
    (secondMarginal (actualTensor S)).rank = (secondFlatten (stateTernaryCoefficients S)).rank := by
  have he : secondMarginal (actualTensor S) =
      ((secondFlatten (stateTernaryCoefficients S)) *
        (secondFlatten (stateTernaryCoefficients S)).conjTranspose).submatrix finTwoEquiv finTwoEquiv := by
    ext i l
    simp [secondMarginal, actualTensor, secondFlatten, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.submatrix_apply, finTwoEquiv]
    ring
  rw [he, Matrix.rank_submatrix, Matrix.rank_self_mul_conjTranspose]

theorem thirdMarginal_actual_rank {G : Library} (S : Gadget G 0 3) :
    (thirdMarginal (actualTensor S)).rank = (thirdFlatten (stateTernaryCoefficients S)).rank := by
  have he : thirdMarginal (actualTensor S) =
      ((thirdFlatten (stateTernaryCoefficients S)) *
        (thirdFlatten (stateTernaryCoefficients S)).conjTranspose).submatrix finTwoEquiv finTwoEquiv := by
    ext i l
    simp [thirdMarginal, actualTensor, thirdFlatten, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.submatrix_apply, finTwoEquiv]
    ring
  rw [he, Matrix.rank_submatrix, Matrix.rank_self_mul_conjTranspose]

end AmplitudeNorm.CompactGHZ
