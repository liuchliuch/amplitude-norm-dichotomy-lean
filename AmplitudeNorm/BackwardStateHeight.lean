import AmplitudeNorm.AlgebraicDataField
import AmplitudeNorm.ProjectiveWords
import PlanarHom.EncodingSizeBounds

noncomputable section
open scoped BigOperators
open Matrix
namespace AmplitudeNorm
open PlanarHom Complexity IntegerCoordinateBounds EncodingSizeBounds MachineComposition
namespace AlgebraicDataField

variable (F : AlgebraicDataField) {α : Type*} [Fintype α]

def alphabetCoordinates (a : α → F.fixedField) : ClearedCoordinates F.fieldBasis a :=
  Classical.choice (exists_clearedCoordinates F.fieldBasis a)

/-- A fixed alphabet sum with exponentially many equal-length words still has
polynomial bit length. The words need not be enumerated by an algorithm. -/
theorem sum_words_encoding_length_le (a : α → F.fixedField) (B k : ℕ)
    {J : Type*} [Fintype J] (w : J → List α)
    (hlen : ∀ j, (w j).length = k + 1) (hcard : Fintype.card J ≤ B ^ (k + 2)) :
    (F.fieldEncoding.encode (∑ j, ((w j).map a).prod)).length ≤
      (coordinateOutputPolynomial F.fieldDimension
        (B * growthConstant (F.alphabetCoordinates a))
        (F.alphabetCoordinates a).denominator).eval (k + 2) := by
  let d := F.alphabetCoordinates a
  have h := rational_coordinates_length_le
    (C := B * growthConstant d) (D := d.denominator) (n := k + 2)
    (F.fieldCoordinates (∑ j, ((w j).map a).prod)) (by
      intro i
      refine ⟨∑ j, numeratorWord d (w j) i, d.denominator ^ (k + 2), ?_, ?_, le_rfl⟩
      · change F.fieldBasis.equivFun _ i = _
        rw [coordinates_sum_words F.fieldBasis d w (k + 1) hlen i]
        simp [Rat.mkRat_eq_div, Nat.cast_pow, Nat.add_assoc]
      · have hn := sum_words_numerator_bound F.fieldBasis d w (k + 1) hlen i
        apply hn.trans
        simpa [mul_pow, Nat.add_assoc] using
          Nat.mul_le_mul_right (growthConstant d ^ (k + 2)) hcard)
  exact h

variable {σ τ : Type*} [Fintype σ] [Fintype τ] (n : ℕ)

/-- Alphabet containing all fixed matrix entries and all fixed starting entries. -/
def matrixVectorAlphabet (M : σ → Matrix (Fin n) (Fin n) F.fixedField)
    (v : τ → Fin n → F.fixedField) :
    (σ × Fin n × Fin n) ⊕ (τ × Fin n) → F.fixedField :=
  Sum.elim (fun x => M x.1 x.2.1 x.2.2) (fun x => v x.1 x.2)

/-- Homogeneous coordinates after the indicated matrix word, with no normalization. -/
def matrixWordVector (M : σ → Matrix (Fin n) (Fin n) F.fixedField)
    (v : τ → Fin n → F.fixedField) : List σ → τ → Fin n → F.fixedField
  | [], t => v t
  | a :: w, t => M a *ᵥ matrixWordVector M v w t

/-- Paths keep multiplicity, including when entries coincide. -/
def matrixVectorWords : List σ → τ → Fin n →
    List (List ((σ × Fin n × Fin n) ⊕ (τ × Fin n)))
  | [], t, i => [[Sum.inr (t,i)]]
  | a :: w, t, i => (List.finRange n).flatMap fun j =>
      (matrixVectorWords w t j).map (Sum.inl (a,i,j) :: ·)

omit [Fintype σ] [Fintype τ] in
theorem matrixVectorWords_length (w : List σ) (t : τ) (i : Fin n)
    (q) (hq : q ∈ matrixVectorWords n w t i) : q.length = w.length + 1 := by
  induction w generalizing i q with
  | nil => simp [matrixVectorWords] at hq; subst q; rfl
  | cons a w ih =>
    simp only [matrixVectorWords, List.mem_flatMap] at hq
    obtain ⟨j, _, hq⟩ := hq
    obtain ⟨q, hmem, rfl⟩ := List.mem_map.mp hq
    simp [ih j q hmem]

omit [Fintype σ] [Fintype τ] in
theorem matrixVectorWords_count (w : List σ) (t : τ) (i : Fin n) :
    (matrixVectorWords n w t i).length ≤ n ^ w.length := by
  induction w generalizing i with
  | nil => simp [matrixVectorWords]
  | cons a w ih =>
    simp only [matrixVectorWords, List.length_flatMap, List.length_cons, pow_succ]
    calc
      _ ≤ ((List.finRange n).map (fun _ => n ^ w.length)).sum := by
        apply List.sum_le_sum
        intro j hj
        simpa using ih j
      _ = _ := by simp [Nat.mul_comm]

omit [Fintype σ] [Fintype τ] in
theorem matrixVectorWords_eval
    (M : σ → Matrix (Fin n) (Fin n) F.fixedField) (v : τ → Fin n → F.fixedField)
    (w : List σ) (t : τ) (i : Fin n) :
    F.matrixWordVector n M v w t i =
      ((matrixVectorWords n w t i).map fun q =>
        (q.map (F.matrixVectorAlphabet n M v)).prod).sum := by
  induction w generalizing i with
  | nil => simp [matrixWordVector, matrixVectorWords, matrixVectorAlphabet]
  | cons a w ih =>
    change (∑ j, M a i j * F.matrixWordVector n M v w t j) = _
    rw [matrixVectorWords, List.map_flatMap, List.flatMap_def, List.sum_flatten]
    simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
    change (∑ j, M a i j * F.matrixWordVector n M v w t j) =
      ((List.finRange n).map (fun j => ((matrixVectorWords n w t j).map
        (fun q => M a i j * (q.map (F.matrixVectorAlphabet n M v)).prod)).sum)).sum
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    apply Finset.sum_congr rfl
    intro j _
    rw [List.sum_map_mul_left, ← ih]

variable (M : σ → Matrix (Fin n) (Fin n) F.fixedField)
    (v : τ → Fin n → F.fixedField)

def matrixWordHeightPolynomial : Polynomial ℕ :=
  (coordinateOutputPolynomial F.fieldDimension
    ((n + 1) * growthConstant (F.alphabetCoordinates (F.matrixVectorAlphabet n M v)))
    (F.alphabetCoordinates (F.matrixVectorAlphabet n M v)).denominator).comp
      (Polynomial.X + Polynomial.C 2)

/-- Unconditional polynomial height of every homogeneous coordinate of every word. -/
theorem matrixWordVector_encoding_length_le (w : List σ) (t : τ) (i : Fin n) :
    (F.fieldEncoding.encode (F.matrixWordVector n M v w t i)).length ≤
      (F.matrixWordHeightPolynomial n M v).eval w.length := by
  let l := matrixVectorWords n w t i
  have hs : (∑ j : Fin l.length,
      (((l.get j).map (F.matrixVectorAlphabet n M v)).prod)) =
      (l.map fun q => (q.map (F.matrixVectorAlphabet n M v)).prod).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn ((fun q => (q.map (F.matrixVectorAlphabet n M v)).prod) ∘ l.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have h := F.sum_words_encoding_length_le (F.matrixVectorAlphabet n M v)
    (n + 1) w.length (fun j : Fin l.length => l.get j)
    (fun j => matrixVectorWords_length n w t i _ (List.get_mem _ _)) (by
      simp only [Fintype.card_fin]
      apply (matrixVectorWords_count n w t i).trans
      exact (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hs, ← F.matrixVectorWords_eval n M v w t i] at h
  simpa [matrixWordHeightPolynomial, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] using h

def matrixWordRatioHeightPolynomial : Polynomial ℕ :=
  (outputLengthPolynomial (Classical.choice F.fp_field_division)).comp
    (Polynomial.C 3 * F.matrixWordHeightPolynomial n M v + Polynomial.C 1)

/-- Canonical ratios are polynomially bounded even at zero denominators, since
field division is total; geometric applications separately prove nonvanishing. -/
theorem matrixWordVector_ratio_encoding_length_le (w : List σ) (t : τ) (i j : Fin n) :
    (F.fieldEncoding.encode
      (F.matrixWordVector n M v w t i / F.matrixWordVector n M v w t j)).length ≤
      (F.matrixWordRatioHeightPolynomial n M v).eval w.length := by
  have h := encoded_output_length_le (Classical.choice F.fp_field_division)
    (F.matrixWordVector n M v w t i, F.matrixWordVector n M v w t j)
  apply h.trans
  rw [matrixWordRatioHeightPolynomial, Polynomial.eval_comp]
  apply natPolynomial_monotone
  rw [BitEncoding.prod_length]
  have hi := F.matrixWordVector_encoding_length_le n M v w t i
  have hj := F.matrixWordVector_encoding_length_le n M v w t j
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

omit [Fintype σ] [Fintype τ] in
/-- The recurrence is exactly the ordered matrix product acting on the initial vector. -/
theorem matrixWordVector_eq_prod (w : List σ) (t : τ) :
    F.matrixWordVector n M v w t = (w.map M).prod *ᵥ v t := by
  induction w with
  | nil => simp [matrixWordVector]
  | cons a w ih => simp [matrixWordVector, ih, Matrix.mulVec_mulVec]

/-- Fixed-width vector encoding adds only linear framing overhead. -/
theorem field_vector_length_le {d b : ℕ} (x : Fin d → F.fixedField)
    (h : ∀ i, (F.fieldEncoding.encode (x i)).length ≤ b) :
    ((F.fieldEncoding.vector d).encode x).length ≤
      2 * Nat.size d + 1 + 2 * d * b + d := by
  simp only [BitEncoding.vector, BitEncoding.list,
    List.length_append, BitEncoding.frame_length, BitEncoding.frames_length,
    List.length_ofFn, List.map_ofFn, List.sum_ofFn]
  change 2 * (Computability.encodeNat d).length + 1 +
    (2 * (∑ i, (F.fieldEncoding.encode (x i)).length) + d) ≤ _
  rw [BinaryArithmetic.encodeNat_length]
  have hs : ∑ i, (F.fieldEncoding.encode (x i)).length ≤ d * b := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  nlinarith

def matrixWordProjectiveHeightPolynomial (d : ℕ) : Polynomial ℕ :=
  Polynomial.C (2 * Nat.size d + 1 + d) +
    Polynomial.C (2 * d) * F.matrixWordRatioHeightPolynomial n M v

/-- Polynomial bound for the entire affine state obtained from homogeneous
coordinates, with any fixed choice of coordinate indices and denominator. -/
theorem matrixWordVector_projective_encoding_length_le
    {d : ℕ} (indices : Fin d → Fin n) (denominator : Fin n)
    (w : List σ) (t : τ) :
    ((F.fieldEncoding.vector d).encode (fun i =>
      F.matrixWordVector n M v w t (indices i) /
        F.matrixWordVector n M v w t denominator)).length ≤
      (F.matrixWordProjectiveHeightPolynomial n M v d).eval w.length := by
  have h := F.field_vector_length_le (fun i =>
    F.matrixWordVector n M v w t (indices i) /
      F.matrixWordVector n M v w t denominator)
    (fun i => F.matrixWordVector_ratio_encoding_length_le n M v w t (indices i) denominator)
  simpa [matrixWordProjectiveHeightPolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using h

section Reindex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) (A : σ → Matrix ι ι F.fixedField)
    (u : τ → ι → F.fixedField)

omit [Fintype σ] [Fintype τ] in
/-- Reindexing permits arbitrary fixed finite homogeneous coordinate types. -/
theorem matrixWordVector_reindex (w : List σ) (t : τ) (i : Fin n) :
    F.matrixWordVector n (fun a i j => A a (e i) (e j))
      (fun t i => u t (e i)) w t i = ((w.map A).prod *ᵥ u t) (e i) := by
  induction w generalizing i with
  | nil => simp [matrixWordVector]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec]
    simp only [matrixWordVector, Matrix.mulVec, dotProduct]
    simp_rw [ih]
    exact e.sum_comp (fun j => A a (e i) j * ((w.map A).prod *ᵥ u t) j)

/-- Whole-vector projective size for arbitrary finite homogeneous indices. -/
theorem matrix_product_projective_encoding_length_le
    {d : ℕ} (indices : Fin d → ι) (denominator : ι) (w : List σ) (t : τ) :
    ((F.fieldEncoding.vector d).encode (fun i =>
      ((w.map A).prod *ᵥ u t) (indices i) /
        ((w.map A).prod *ᵥ u t) denominator)).length ≤
      (F.matrixWordProjectiveHeightPolynomial n
        (fun a i j => A a (e i) (e j)) (fun t i => u t (e i)) d).eval w.length := by
  have h := F.matrixWordVector_projective_encoding_length_le n
    (fun a i j => A a (e i) (e j)) (fun t i => u t (e i))
    (fun i => e.symm (indices i)) (e.symm denominator) w t
  simpa only [F.matrixWordVector_reindex n e A u, Equiv.apply_symm_apply] using h
end Reindex

/-- Direct interface for the actual affine state encoding used by backward iteration. -/
theorem option_matrixWord_projective_height
    (A : σ → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (u : τ → Option (Fin n) → F.fixedField) :
    ∃ p : Polynomial ℕ, ∀ (w : List σ) (t : τ),
      ((F.fieldEncoding.vector n).encode (fun i =>
        ((ProjectiveWords.matrixWord A w) *ᵥ u t) (some i) /
          ((ProjectiveWords.matrixWord A w) *ᵥ u t) none)).length ≤ p.eval w.length := by
  refine ⟨F.matrixWordProjectiveHeightPolynomial (n + 1)
    (fun a i j => A a (finSuccEquiv n i) (finSuccEquiv n j))
    (fun t i => u t (finSuccEquiv n i)) n, ?_⟩
  intro w t
  have heq : ProjectiveWords.matrixWord A w = (w.map A).prod := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [ProjectiveWords.matrixWord, ih]
  rw [heq]
  exact F.matrix_product_projective_encoding_length_le (n + 1) (finSuccEquiv n)
    A u some none w t

end AlgebraicDataField
end AmplitudeNorm
