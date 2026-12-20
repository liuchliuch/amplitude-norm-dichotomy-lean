import AmplitudeNorm.DaggerLibrary
import AmplitudeNorm.GadgetComposition

/-! Actual positive unequal diagonal witnesses in the auxiliary dagger library.
The construction is literal composition of a gadget and its physical adjoint;
no matrix addition or trace is used as an available operation. -/
noncomputable section
namespace AmplitudeNorm.PositiveUnaryWitness

def columnMass {n : ℕ} (U : QMatrix n) (x : Bits n) : ℝ :=
  ∑ y, Complex.normSq (U y x)

theorem columnMass_pos {n : ℕ} (U : QMatrix n) (h : IsMonomial U) (x : Bits n) :
    0 < columnMass U x := by
  obtain ⟨y,hy,_⟩ := h.1 x
  apply Finset.sum_pos'
  · intro z hz; exact Complex.normSq_nonneg _
  · refine ⟨y, Finset.mem_univ _, ?_⟩
    simpa only [Complex.normSq_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hy)

theorem gram_diagonal {n : ℕ} (U : QMatrix n) (h : IsMonomial U) :
    U.conjTranspose * U = Matrix.diagonal (fun x => (columnMass U x : ℂ)) := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hxz : x = z
  · subst z
    rw [Matrix.diagonal_apply_eq]
    simp only [columnMass, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact (Complex.normSq_eq_conj_mul_self (z := U y x)).symm
  · rw [Matrix.diagonal_apply_ne _ hxz]
    apply Finset.sum_eq_zero
    intro y hy
    by_cases hxy : U y x = 0
    · simp [hxy]
    · have hzy : U y z = 0 := by
        by_contra hn
        exact hxz ((h.2 y).unique hxy hn)
      simp [hzy]

theorem unary_columnMass_eq_ite (U : QMatrix 1) (x : Bits 1) :
    columnMass U x = if x 0 then columnMass U (fun _ => true) else columnMass U (fun _ => false) := by
  have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
  cases h : x 0
  · have he : x = fun _ => false := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
    rw [he]; rfl
  · have he : x = fun _ => true := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
    rw [he]; rfl

theorem unequal_columnMass_of_not_scalar (U : QMatrix 1) (h : IsMonomial U)
    (hn : ¬ IsScalarUnitary U) :
    columnMass U (fun _ => false) ≠ columnMass U (fun _ => true) := by
  intro he
  apply hn
  refine ⟨columnMass U (fun _ => false), columnMass_pos U h _, ?_⟩
  rw [gram_diagonal U h]
  classical
  ext y x
  have hc : columnMass U y = columnMass U (fun _ => false) := by
    rw [unary_columnMass_eq_ite U y]
    split <;> simp_all
  simp [Matrix.diagonal_apply, Matrix.one_apply, hc]

/-- From the original forward nonscalar witness, build a genuine positive,
invertible, unequal diagonal unary in Γ=G∪G†. No orientation of its ratio
and no physical inverse resource is assumed here. -/
theorem exists_positive_diagonal {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hT : G.HasUnaryFilter) :
    ∃ P : Gadget (DaggerLibrary.library G) 1 1, ∃ a b : ℝ,
      0 < a ∧ 0 < b ∧ a ≠ b ∧
      P.matrix = Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) := by
  obtain ⟨T, hd, hn⟩ := hT
  have hm := T.monomial_of_no_coherence hG hd
  let E := DaggerLibrary.embedGadget T
  refine ⟨GadgetComposition.compose E (DaggerLibrary.daggerGadget E),
    columnMass T.matrix (fun _ => false), columnMass T.matrix (fun _ => true),
    columnMass_pos _ hm _, columnMass_pos _ hm _, unequal_columnMass_of_not_scalar _ hm hn, ?_⟩
  rw [GadgetComposition.compose_matrix, DaggerLibrary.daggerGadget_matrix]
  change (DaggerLibrary.embedGadget T).matrix.conjTranspose *
    (DaggerLibrary.embedGadget T).matrix = _
  rw [DaggerLibrary.embedGadget_matrix, gram_diagonal _ hm]
  congr 1
  funext x
  rw [unary_columnMass_eq_ite]

end AmplitudeNorm.PositiveUnaryWitness
