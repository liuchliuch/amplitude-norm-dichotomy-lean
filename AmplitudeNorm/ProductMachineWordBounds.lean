import AmplitudeNorm.ProductMachineWordTrace
import AmplitudeNorm.BackwardStateHeight

noncomputable section
namespace AmplitudeNorm.ProductMachineWordBounds
open scoped BigOperators
open ProductMachineTransition ProductMachineWordTrace
open PlanarHom Complexity
variable (G : Library) (D : ProductMachineFieldSemantics.LocalData G)
def dataField : AlgebraicDataField := ⟨G.fixedField, inferInstance⟩
def matrix (a : Letter G) : Matrix (Fin 2) (Fin 2) G.fixedField :=
  fun i j => D.unary a.1 a.2 (finTwoEquiv i) (finTwoEquiv j)
def start (b : Option Bool) (i : Fin 2) : G.fixedField :=
  if finTwoEquiv i then (initial G b).2 else (initial G b).1

theorem word_eq (w : List (Letter G)) (b : Option Bool) (i : Fin 2) :
    (dataField G).matrixWordVector 2 (matrix G D) (start G) w b i =
      if finTwoEquiv i then (word G D w b).2 else (word G D w b).1 := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [AlgebraicDataField.matrixWordVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ih]
    fin_cases i <;> simp [matrix, word, unary, finTwoEquiv] <;> rfl

def vectorBound : Polynomial ℕ :=
  Polynomial.C 3 * (dataField G).matrixWordHeightPolynomial 2 (matrix G D) (start G) + 1

theorem traced_length {k : ℕ} (v : Vec G) (h : Traced G D k v) :
    ((vecEncoding G).encode v).length ≤ (vectorBound G D).eval k := by
  obtain ⟨w,b,hw,rfl⟩ := h
  have h0 := (dataField G).matrixWordVector_encoding_length_le 2 (matrix G D) (start G) w b 0
  have h1 := (dataField G).matrixWordVector_encoding_length_le 2 (matrix G D) (start G) w b 1
  rw [word_eq] at h0 h1
  simp only [finTwoEquiv] at h0 h1
  have hm := MachineComposition.natPolynomial_monotone ((dataField G).matrixWordHeightPolynomial 2 (matrix G D) (start G)) hw
  dsimp only at hm
  change (G.fieldEncoding.encode (word G D w b).1).length ≤ _ at h0
  change (G.fieldEncoding.encode (word G D w b).2).length ≤ _ at h1
  rw [vecEncoding, BitEncoding.prod_length]
  simp only [vectorBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  omega

def scalarMatrix (a : Fin G.gateCount) : Matrix (Fin 1) (Fin 1) G.fixedField := fun _ _ => D.scalar a

theorem scalarWord_eq (w : List (Fin G.gateCount)) :
    (dataField G).matrixWordVector 1 (scalarMatrix G D) (fun _ : Unit => fun _ => 1) w () 0 =
      (w.map D.scalar).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [AlgebraicDataField.matrixWordVector, Matrix.mulVec, dotProduct, scalarMatrix, ih]
    rfl

def scalarBound : Polynomial ℕ :=
  (dataField G).matrixWordHeightPolynomial 1 (scalarMatrix G D) (fun _ : Unit => fun _ => 1)

theorem scalarTraced_length {k : ℕ} (x : G.fixedField) (h : ScalarTraced G D k x) :
    (G.fieldEncoding.encode x).length ≤ (scalarBound G D).eval k := by
  obtain ⟨w,hw,rfl⟩ := h
  have hh := (dataField G).matrixWordVector_encoding_length_le 1 (scalarMatrix G D)
    (fun _ : Unit => fun _ => 1) w () 0
  rw [scalarWord_eq] at hh
  exact hh.trans (MachineComposition.natPolynomial_monotone _ hw)

end AmplitudeNorm.ProductMachineWordBounds
