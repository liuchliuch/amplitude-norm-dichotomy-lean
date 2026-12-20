import AmplitudeNorm.StabilizerRowOperations

/-! The polynomially computed n tableau rows determine exactly the rank-one
output projector, not merely an incomplete collection of fixed-state equations. -/
noncomputable section
namespace AmplitudeNorm.StabilizerTableauProjector
open CliffordTableau CliffordInitialTableau PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}

theorem diagonal_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fs : List (ι → ℂ)) :
    (fs.map Matrix.diagonal).prod = Matrix.diagonal (fun x => (fs.map (fun f => f x)).prod) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons,List.prod_cons,ih,Matrix.diagonal_mul_diagonal]

theorem basis_factor (x : Bits n) (i : Fin n) :
    (1 : QMatrix n) + matrix (basisLabel x i) =
      Matrix.diagonal (fun y => if y i = x i then 2 else 0) := by
  classical
  rw [basisLabel_matrix]
  ext y z
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Z_apply,
    Matrix.diagonal_apply,sign_single]
  by_cases h : y = z
  · subst y
    cases hx : x i <;> cases hz : z i <;> norm_num [hx,hz]
  · simp [h]

theorem coordinate_factor_product (x y : Bits n) :
    (∏ i : Fin n, if y i = x i then (2 : ℂ) else 0) = if y = x then 2^n else 0 := by
  classical
  by_cases h : y = x
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The n signed computational Z rows give the exact basis projector. -/
theorem basis_projector_product (x : Bits n) :
    (List.ofFn (fun i : Fin n => (1 : QMatrix n) + matrix (basisLabel x i))).prod =
      (2 : ℂ)^n • basisProjector x := by
  classical
  simp_rw [basis_factor]
  have hd := diagonal_list_prod (List.ofFn (fun i : Fin n => fun y : Bits n => if y i = x i then (2 : ℂ) else 0))
  simp only [List.map_ofFn,Function.comp_def] at hd
  rw [hd]
  ext y z
  simp only [List.map_ofFn,List.prod_ofFn,Matrix.diagonal_apply,Matrix.smul_apply,
    smul_eq_mul,basisProjector]
  rw [coordinate_factor_product]
  by_cases hyz : y = z
  · subst z
    by_cases hy : y = x <;> simp [hy]
  · have hn : ¬ (y = x ∧ z = x) := fun h => hyz (h.1.trans h.2.symm)
    simp [hyz,hn]

theorem conjugate_product (U : QMatrix n) (hu : U.conjTranspose * U = 1)
    (hur : U * U.conjTranspose = 1) (ls : List (QMatrix n)) :
    (ls.map (fun A => U * A * U.conjTranspose)).prod = U * ls.prod * U.conjTranspose := by
  induction ls with
  | nil => simpa using hur.symm
  | cons a ls ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U, hu,Matrix.one_mul]

theorem conjugate_one_add (U : QMatrix n) (hur : U * U.conjTranspose = 1) (A : QMatrix n) :
    U * (1 + A) * U.conjTranspose = 1 + U * A * U.conjTranspose := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hur]

/-- Completeness of the n-row tableau: its projector product is exactly the
Clifford column's rank-one density matrix, with the correct normalization. -/
theorem tableau_projector (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))
    {n : ℕ} (C : Circuit G n) (x : Bits n) :
    (List.ofFn (fun i : Fin n => (1 : QMatrix n) + matrix (outputLabel G D hD C x i))).prod =
      (2 : ℂ)^n • (C.frameEval D * basisProjector x * (C.frameEval D).conjTranspose) := by
  have hu : (C.frameEval D).conjTranspose * C.frameEval D = 1 := by
    rw [Circuit.frameEval_eq]
    exact CliffordFrameAlgebraic.conjugate_left_unitary D _ (CircuitUnitarity.circuit_left_unitary C)
  have hur : C.frameEval D * (C.frameEval D).conjTranspose = 1 := by
    rw [Circuit.frameEval_eq,← CliffordFrameAlgebraic.conjugate_star,← D.conjugate_mul,
      CircuitUnitarity.circuit_right_unitary,D.conjugate_one]
  have hm (i : Fin n) :
      (1 : QMatrix n) + matrix (outputLabel G D hD C x i) =
        C.frameEval D * (1 + matrix (basisLabel x i)) * (C.frameEval D).conjTranspose := by
    rw [outputLabel,CliffordTableauRun.physicalRun_correct,conjugate_one_add _ hur]
  simp_rw [hm]
  have hp := conjugate_product _ hu hur (List.ofFn (fun i : Fin n => (1 : QMatrix n) + matrix (basisLabel x i)))
  simp only [List.map_ofFn,Function.comp_def] at hp
  rw [hp,basis_projector_product,Matrix.mul_smul,Matrix.smul_mul]

theorem tableau_projector_entry (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))
    {n : ℕ} (C : Circuit G n) (x y z : Bits n) :
    ((List.ofFn (fun i : Fin n => (1 : QMatrix n) + matrix (outputLabel G D hD C x i))).prod) y z =
      (2 : ℂ)^n * (C.frameEval D y x * star (C.frameEval D z x)) := by
  rw [tableau_projector,Matrix.smul_apply,smul_eq_mul,conjugate_basisProjector]

end AmplitudeNorm.StabilizerTableauProjector
