import AmplitudeNorm.SelectedSectorWords

namespace AmplitudeNorm.PhysicalFlowClosure
open CircuitUnitarity PhysicalRestrictionClosure OddProjectionOverlap
open scoped Matrix.Norms.L2Operator

/-- Nonzero scalar saturation of actual forward square gadgets of a fixed arity. -/
noncomputable def actual (G : Library) (n : ℕ) : Submonoid (QMatrix n) where
  carrier := {M | ∃ T : Gadget G n n, ∃ z : ℂ, z ≠ 0 ∧ z • T.matrix = M}
  one_mem' := by
    refine ⟨GadgetNetwork.identity G n,1,one_ne_zero,?_⟩
    simp [GadgetNetwork.identity_matrix]
  mul_mem' := by
    rintro A B ⟨T,z,hz,rfl⟩ ⟨U,w,hw,rfl⟩
    refine ⟨GadgetComposition.compose U T,z*w,mul_ne_zero hz hw,?_⟩
    rw [GadgetComposition.compose_matrix]
    simp [smul_smul,mul_comm]

noncomputable def physicalClosure (G : Library) (n : ℕ) : Submonoid (QMatrix n) :=
  (actual G n).topologicalClosure

theorem actual_mem {G : Library} {n : ℕ} (T : Gadget G n n) : T.matrix ∈ actual G n :=
  ⟨T,1,one_ne_zero,by simp⟩

theorem actual_mem_closure {G : Library} {n : ℕ} (T : Gadget G n n) :
    T.matrix ∈ physicalClosure G n := Submonoid.le_topologicalClosure _ (actual_mem T)

theorem continuous_lift {m n : ℕ} (p : Fin m ↪ Fin n) :
    Continuous (liftMatrix p : QMatrix m → QMatrix n) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro x
  unfold liftMatrix
  split_ifs <;> fun_prop

theorem lift_smul {m n : ℕ} (p : Fin m ↪ Fin n) (z : ℂ) (M : QMatrix m) :
    liftMatrix p (z • M) = z • liftMatrix p M := by
  classical
  ext y x
  simp only [liftMatrix,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp

/-- Placement passes to physical closure via an actual tensor/bypass compiler. -/
theorem lift_mem_closure {G : Library} {m k : ℕ} (p : Fin m ↪ Fin (m+k))
    {M : QMatrix m} (hM : M ∈ physicalClosure G m) :
    liftMatrix p M ∈ physicalClosure G (m+k) := by
  have h := image_closure_subset_closure_image (continuous_lift p)
    (Set.mem_image_of_mem (liftMatrix p) hM)
  apply (closure_mono ?_) h
  rintro N ⟨A,⟨T,z,hz,rfl⟩,rfl⟩
  refine ⟨place T p,z,hz,?_⟩
  rw [place_matrix,lift_smul]

/-- Auxiliary dagger circuits are approximable by original forward gadgets. -/
theorem dagger_gadget_mem {G : Library} {n : ℕ} (T : Gadget (DaggerLibrary.library G) n n) :
    T.matrix ∈ physicalClosure G n := by
  have h := DaggerLibrary.gadget_mem_forward_closure T
  apply (closure_mono ?_) h
  rintro M ⟨C,rfl⟩
  apply actual_mem

/-- The open identity neighborhood allows all physical approximants to be selected
actual letters, rather than merely claiming their limit has exact parity. -/
theorem selected_approximation {G : Library} {M : QMatrix 2}
    (hM : M ∈ physicalClosure G 2) (hN : M ∈ ExactSectorPreservation.diagonalNeighborhood) :
    M ∈ closure {N : QMatrix 2 | ∃ T : Gadget G 2 2,
      SelectedSectorWords.Selected G T ∧ ∃ z : ℂ, z ≠ 0 ∧ z • T.matrix = N} := by
  have h := ExactSectorPreservation.diagonalNeighborhood_open.inter_closure ⟨hN,hM⟩
  apply (closure_mono ?_) h
  rintro N ⟨hN,⟨T,z,hz,hT⟩⟩
  exact ⟨T,⟨z,hz,hT ▸ hN⟩,z,hz,hT⟩

noncomputable def liftRingHom {m n : ℕ} (p : Fin m ↪ Fin n) : QMatrix m →+* QMatrix n where
  toFun := liftMatrix p
  map_one' := lift_one p
  map_mul' := lift_mul p
  map_zero' := by
    classical
    ext y x
    simp [liftMatrix]
  map_add' := by
    classical
    intro A B
    ext y x
    simp only [liftMatrix,Matrix.add_apply]
    split_ifs <;> simp

noncomputable local instance (n : ℕ) : NormedAlgebra ℝ (QMatrix n) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

noncomputable local instance (n : ℕ) : NormedAlgebra ℚ (QMatrix n) :=
  NormedAlgebra.restrictScalars ℚ ℝ (QMatrix n)

attribute [local instance 100] LieRing.ofAssociativeRing

theorem lift_exp {m n : ℕ} (p : Fin m ↪ Fin n) (X : QMatrix m) :
    liftMatrix p (NormedSpace.exp X) = NormedSpace.exp (liftMatrix p X) :=
  NormedSpace.map_exp (liftRingHom p) (continuous_lift p) X

/-- Real-time infinitesimal generators are those whose full exponential flows are
in forward physical projective closure. Trotter and brackets were proved analytically. -/
noncomputable def physicalLie (G : Library) (n : ℕ) : LieSubalgebra ℝ (QMatrix n) :=
  ClosedSubgroupLie.generatorLieSubalgebra (physicalClosure G n) isClosed_closure

@[simp] theorem mem_physicalLie (G : Library) (n : ℕ) (X : QMatrix n) :
    X ∈ physicalLie G n ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ physicalClosure G n := Iff.rfl

theorem lift_generator {G : Library} {m k : ℕ} (p : Fin m ↪ Fin (m+k))
    {X : QMatrix m} (hX : X ∈ physicalLie G m) : liftMatrix p X ∈ physicalLie G (m+k) := by
  intro t
  have he : t • liftMatrix p X = liftMatrix p (t • X) := by
    classical
    ext y x
    simp only [liftMatrix,Matrix.smul_apply]
    split_ifs <;> simp
  rw [he,← lift_exp]
  exact lift_mem_closure p (hX t)

noncomputable def unaryZ : QMatrix 1 :=
  Matrix.diagonal (fun x => if x 0 then (-1:ℂ) else 1)

theorem exp_unaryZ (t : ℝ) : NormedSpace.exp (t • unaryZ) =
    PositiveFilterClosure.positiveDiagonal (Real.exp t) (Real.exp (-t)) := by
  rw [unaryZ,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  unfold PositiveFilterClosure.positiveDiagonal
  congr 1
  funext x
  cases hx : x 0 <;>
    simp [hx,Pi.exp_def,Complex.real_smul,← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]

/-- The positive-diagonal lemma now supplies actual physical Lie generators. -/
theorem unaryZ_generator {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter) :
    unaryZ ∈ physicalLie G 1 := by
  intro t
  rw [exp_unaryZ]
  exact PhysicalOddExistence.all_z_filters hG hf t

/-- Every wire's Z is obtained by physical placement, not assumed control access. -/
theorem localZ_generator {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    {k : ℕ} (p : Fin 1 ↪ Fin (1+k)) : liftMatrix p unaryZ ∈ physicalLie G (1+k) :=
  lift_generator p (unaryZ_generator hG hf)

/-- Conjugation by a unit whose two directions are physically approximable
preserves actual exponential generators. -/
theorem unit_conjugate_generator {G : Library} {n : ℕ} (u : (QMatrix n)ˣ)
    (hu : (u : QMatrix n) ∈ physicalClosure G n)
    (hi : ((u⁻¹ : (QMatrix n)ˣ) : QMatrix n) ∈ physicalClosure G n)
    {X : QMatrix n} (hX : X ∈ physicalLie G n) :
    (u : QMatrix n) * X * (↑u⁻¹ : QMatrix n) ∈ physicalLie G n := by
  intro t
  have he : t • ((u : QMatrix n) * X * (↑u⁻¹ : QMatrix n)) =
      (u : QMatrix n) * (t • X) * (↑u⁻¹ : QMatrix n) := by simp [smul_mul_assoc,mul_smul_comm]
  rw [he,NormedSpace.exp_units_conj]
  exact (physicalClosure G n).mul_mem ((physicalClosure G n).mul_mem hu (hX t)) hi

noncomputable def circuitUnit {G : Library} {n : ℕ} (C : Circuit G n) : (QMatrix n)ˣ where
  val := C.eval
  inv := C.eval.conjTranspose
  val_inv := circuit_right_unitary C
  inv_val := circuit_left_unitary C

/-- Literal Γ circuit conjugation is available in original forward closure. -/
theorem circuit_conjugate_generator {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) n) {X : QMatrix n} (hX : X ∈ physicalLie G n) :
    C.eval.conjTranspose * X * C.eval ∈ physicalLie G n := by
  have hu : C.eval ∈ physicalClosure G n := by
    simpa only [FilteredCircuitProbabilities.circuitGadget_matrix] using
      dagger_gadget_mem (FilteredCircuitProbabilities.circuitGadget C)
  have hi : C.eval.conjTranspose ∈ physicalClosure G n := by
    simpa only [FilteredCircuitProbabilities.circuitGadget_matrix,DaggerLibrary.daggerCircuit_eval] using
      dagger_gadget_mem (FilteredCircuitProbabilities.circuitGadget (DaggerLibrary.daggerCircuit C))
  exact unit_conjugate_generator ((circuitUnit C)⁻¹) hi hu hX

theorem lift_diagonal {m n : ℕ} (p : Fin m ↪ Fin n) (d : Bits m → ℂ) :
    liftMatrix p (Matrix.diagonal d) = Matrix.diagonal (fun x => d (x ∘ p)) := by
  classical
  ext y x
  have he : SameOutside p y x → y ∘ p = x ∘ p → y=x := by
    intro ho hp
    rw [← fill_recover p x y ho,hp,fill_recover p x x (fun _ _ => rfl)]
  by_cases hyx : y=x
  · subst y
    simp [liftMatrix,SameOutside]
  · by_cases ho : SameOutside p y x
    · have hp : y ∘ p ≠ x ∘ p := fun hp => hyx (he ho hp)
      simp [liftMatrix,ho,Matrix.diagonal_apply,hyx,hp]
    · simp [liftMatrix,ho,Matrix.diagonal_apply,hyx]

/-- The nondiagonal projector already constructed yields a nondiagonal physical
infinitesimal generator, with no assumed hopping availability. -/
theorem exists_offdiagonal_generator {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) :
    ∃ n, ∃ X : QMatrix (1+n), X ∈ physicalLie G (1+n) ∧
      ∃ y x : Bits (1+n), y ≠ x ∧ X y x ≠ 0 := by
  obtain ⟨n,C,hC⟩ := PhysicalOddExistence.nonmonomial_circuit_of_filter hf
  cases n with
  | zero =>
    obtain ⟨x,y,z,hyz,hy,hz⟩ := OddProjectionSeed.exists_two_column_entries C hC
    exact (hyz (Subsingleton.elim _ _)).elim
  | succ n =>
    have hn : n+1=1+n := by omega
    revert C
    rw [hn]
    intro C hC
    obtain ⟨j,y,x,hyx,hp⟩ := OddProjectionSeed.exists_projector_offdiagonal C hC
    let Z := liftMatrix (PhysicalDiagonalFilters.wirePort j) unaryZ
    let X := C.eval.conjTranspose * Z * C.eval
    have hX : X ∈ physicalLie G (1+n) :=
      circuit_conjugate_generator C (localZ_generator hG hf _)
    have he : X = 1 - (2 : ℂ) • (OddProjectionSeed.projectorGadget C j).matrix := by
      have hz : Z = 1-(2:ℂ) • Matrix.diagonal (fun x : Bits (1+n) => if x j = true then 1 else 0) := by
        rw [show Z = liftMatrix (PhysicalDiagonalFilters.wirePort j) unaryZ from rfl,
          unaryZ,lift_diagonal,← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_sub]
        congr 1
        funext x
        cases hx : x j <;> simp [PhysicalDiagonalFilters.wirePort_apply,hx,smul_eq_mul] <;> norm_num
      dsimp only [X]
      rw [hz,OddProjectionSeed.projectorGadget_matrix,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_one,circuit_left_unitary]
      simp [mul_smul_comm,smul_mul_assoc]
    refine ⟨n,X,hX,y,x,hyx,?_⟩
    rw [he]
    simp only [Matrix.sub_apply,Matrix.one_apply,if_neg hyx,Matrix.smul_apply,smul_eq_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hp)

/-- The column-support polynomial identity survives forward projective limits. -/
theorem single_bit_product_zero {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} {M : QMatrix n} (hM : M ∈ physicalClosure G n)
    (x y z : Bits n) (j : Fin n) (hj : y j ≠ z j)
    (ho : ∀ k, k ≠ j → y k = z k) : M y x * M z x = 0 := by
  have hclosed : IsClosed {A : QMatrix n | A y x * A z x = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  apply (closure_minimal ?_ hclosed) hM
  rintro A ⟨T,c,hc,rfl⟩
  by_cases hy : T.matrix y x = 0
  · simp [hy]
  · have hz : T.matrix z x = 0 := by
      by_contra hz
      exact ExactSectorPreservation.not_single_bit_support hG T x y z j hj ho hy hz
    simp [hz]

noncomputable def entryMap {n : ℕ} (y x : Bits n) : QMatrix n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M y x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem entryMap_apply {n : ℕ} (y x : Bits n) (M : QMatrix n) : entryMap y x M = M y x := rfl

/-- The absence of distance-one support also holds for every genuine infinitesimal
generator. It follows by differentiating a closed polynomial identity at exp(0)=I. -/
theorem generator_single_flip_zero {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} {X : QMatrix n} (hX : X ∈ physicalLie G n)
    (x y : Bits n) (j : Fin n) (hj : y j ≠ x j)
    (ho : ∀ k, k ≠ j → y k = x k) : X y x = 0 := by
  have hyx : y ≠ x := fun h => hj (congrFun h j)
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hdy := (entryMap y x).hasFDerivAt.comp_hasDerivAt 0 hd
  have hdx := (entryMap x x).hasFDerivAt.comp_hasDerivAt 0 hd
  have hmul := hdy.mul hdx
  have he : (fun t : ℝ => (NormedSpace.exp (t • X)) y x * (NormedSpace.exp (t • X)) x x) =
      fun _ => (0 : ℂ) := by
    funext t
    exact single_bit_product_zero hG (hX t) x y x j hj ho
  have hmul' : HasDerivAt (fun t : ℝ =>
      (NormedSpace.exp (t • X)) y x * (NormedSpace.exp (t • X)) x x) (X y x) 0 := by
    convert hmul using 1 <;> simp [Function.comp_def,hyx]
    rfl
  rw [he] at hmul'
  exact hmul'.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

end AmplitudeNorm.PhysicalFlowClosure
