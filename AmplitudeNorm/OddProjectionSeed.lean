import AmplitudeNorm.PhysicalRatioRigidity

/-! Actual projector seeds for the odd-resource construction. -/
namespace AmplitudeNorm.OddProjectionSeed
open CircuitUnitarity FilteredCircuitProbabilities ConditionalDistributionRigidity
open PhysicalDiagonalFilters

/-- A nonmonomial unitary circuit has one column with support on two distinct strings. -/
theorem exists_two_column_entries {G : Library} {n : ℕ} (C : Circuit G n)
    (hC : ¬ IsMonomial C.eval) :
    ∃ x y z : Bits n, y ≠ z ∧ C.eval y x ≠ 0 ∧ C.eval z x ≠ 0 := by
  have hd : C.eval.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det (circuit_left_unitary C)
    simp [Matrix.det_mul, hz] at he
  by_contra h
  apply hC
  apply monomial_of_column_sparse C.eval hd
  intro x y z hy hz
  by_contra hyz
  exact h ⟨x,y,z,hyz,hy,hz⟩

/-- A nonmonomial circuit has an actual output bit with two positive probabilities. -/
theorem exists_nondeterministic_bit {G : Library} {n : ℕ} (C : Circuit G n)
    (hC : ¬ IsMonomial C.eval) :
    ∃ x : Bits n, ∃ j : Fin n,
      0 < (circuitLaw C x).mass (Finset.univ.filter (fun y => y j = false)) ∧
      0 < (circuitLaw C x).mass (Finset.univ.filter (fun y => y j = true)) := by
  classical
  obtain ⟨x,y,z,hyz,hy,hz⟩ := exists_two_column_entries C hC
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ z j := by
    by_contra h
    push_neg at h
    exact hyz (funext h)
  have hm (v : Bits n) (hv : C.eval v x ≠ 0) (b : Bool) (hb : v j = b) :
      0 < (circuitLaw C x).mass (Finset.univ.filter (fun y => y j = b)) := by
    apply Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    exact ⟨v, by simp [hb], Complex.normSq_pos.mpr hv⟩
  refine ⟨x,j,?_⟩
  cases hyy : y j <;> cases hzz : z j
  · exact (hj (by simp [hyy,hzz])).elim
  · exact ⟨hm y hy false hyy, hm z hz true hzz⟩
  · exact ⟨hm z hz false hzz, hm y hy true hyy⟩
  · exact (hj (by simp [hyy,hzz])).elim

/-- An idempotent with a nontrivial real diagonal entry must have an off-diagonal entry. -/
theorem idempotent_offdiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P * P = P) (x : ι) (a : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hx : P x x = (a : ℂ)) :
    ∃ y z : ι, y ≠ z ∧ P y z ≠ 0 := by
  by_contra h
  have hoff : ∀ y z, y ≠ z → P y z = 0 := by
    intro y z hyz
    by_contra hn
    exact h ⟨y,z,hyz,hn⟩
  have he : P x x * P x x = P x x := by
    have hm := congrArg (fun M : Matrix ι ι ℂ => M x x) hP
    rw [Matrix.mul_apply] at hm
    rw [Finset.sum_eq_single x] at hm
    · exact hm
    · intro y hy hyx
      simp [hoff y x hyx]
    · simp
  rw [hx] at he
  have he' := congrArg Complex.re he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he'
  nlinarith

/-- Literal projector gadget U†|1><1|_j U in the auxiliary finite library. -/
noncomputable def projectorGadget {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (j : Fin (1+n)) :
    Gadget (DaggerLibrary.library G) (1+n) (1+n) :=
  sandwichGadget C (DaggerLibrary.daggerCircuit C)
    (placeUnary (bitProjector (DaggerLibrary.library G) true) (wirePort j))

theorem projectorGadget_matrix {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (j : Fin (1+n)) :
    (projectorGadget C j).matrix = C.eval.conjTranspose *
      Matrix.diagonal (fun x => if x j = true then (1 : ℂ) else 0) * C.eval := by
  rw [projectorGadget, sandwichGadget_matrix, DaggerLibrary.daggerCircuit_eval,
    placeUnary_diagonal _ _ _ (bitProjector_matrix _ true)]
  rfl

theorem projectorGadget_idempotent {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (j : Fin (1+n)) :
    (projectorGadget C j).matrix * (projectorGadget C j).matrix =
      (projectorGadget C j).matrix := by
  classical
  let Q : QMatrix (1+n) := Matrix.diagonal (fun x => if x j = true then 1 else 0)
  have hQ : Q * Q = Q := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  rw [projectorGadget_matrix]
  change (C.eval.conjTranspose * Q * C.eval) * (C.eval.conjTranspose * Q * C.eval) = _
  calc
    _ = C.eval.conjTranspose * (Q * (C.eval * C.eval.conjTranspose) * Q) * C.eval := by noncomm_ring
    _ = _ := by rw [circuit_right_unitary, Matrix.mul_one, hQ]

theorem projectorGadget_diagonal {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (j : Fin (1+n)) (x : Bits (1+n)) :
    (projectorGadget C j).matrix x x =
      (((circuitLaw C x).mass (Finset.univ.filter (fun y => y j = true))) : ℂ) := by
  classical
  rw [projectorGadget_matrix]
  have he := sandwich_diagonal C (fun y => if y j = true then 1 else 0) x
  simpa [FiniteLaw.mass, Finset.sum_filter, apply_ite] using he

theorem exists_projector_offdiagonal {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (hC : ¬ IsMonomial C.eval) :
    ∃ j : Fin (1+n), ∃ y z : Bits (1+n), y ≠ z ∧ (projectorGadget C j).matrix y z ≠ 0 := by
  obtain ⟨x,j,hf,ht⟩ := exists_nondeterministic_bit C hC
  have hs := event_bit_split (circuitLaw C x) Finset.univ j
  rw [FiniteLaw.mass_univ] at hs
  obtain ⟨y,z,hyz,hp⟩ := idempotent_offdiagonal _ (projectorGadget_idempotent C j) x
    _ ht (by linarith) (projectorGadget_diagonal C j x)
  exact ⟨j,y,z,hyz,hp⟩

/-- The complementary projector is constructed by the other physical pin. -/
noncomputable def complementGadget {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (j : Fin (1+n)) :
    Gadget (DaggerLibrary.library G) (1+n) (1+n) :=
  sandwichGadget C (DaggerLibrary.daggerCircuit C)
    (placeUnary (bitProjector (DaggerLibrary.library G) false) (wirePort j))

theorem complementGadget_matrix {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) (1+n)) (j : Fin (1+n)) :
    (complementGadget C j).matrix = 1 - (projectorGadget C j).matrix := by
  classical
  rw [complementGadget, sandwichGadget_matrix, DaggerLibrary.daggerCircuit_eval,
    placeUnary_diagonal _ _ _ (bitProjector_matrix _ false), projectorGadget_matrix]
  have hd : Matrix.diagonal (fun x : Bits (1+n) => if x j = false then (1:ℂ) else 0) =
      1 - Matrix.diagonal (fun x => if x j = true then (1:ℂ) else 0) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext x
    cases h : x j <;> simp [h]
  change C.eval.conjTranspose * Matrix.diagonal (fun x => if x j = false then (1:ℂ) else 0) * C.eval = _
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, circuit_left_unitary]

end AmplitudeNorm.OddProjectionSeed
