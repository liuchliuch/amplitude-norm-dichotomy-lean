import AmplitudeNorm.PhysicalHopping

namespace AmplitudeNorm.PhysicalSectorHopping
open PhysicalHopping PhysicalFlowClosure PhysicalRestrictionClosure SelectedSectorWords
open SharedRailBracket CircuitUnitarity CircuitTensor GadgetTensor
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every nonzero hopping entry has the same oriented transition on its first rail. -/
theorem hopping_support (v : Bool) (y x : Bits 2) (h : hopping v y x ≠ 0) :
    y 0 = v ∧ x 0 = !v := by
  have h1 : unaryRaise v (y ∘ left 1 1) (x ∘ left 1 1) ≠ 0 := left_ne_zero_of_mul h
  have hy : y ∘ left 1 1 = (fun _ => v) := by
    by_contra hy
    apply h1
    exact Matrix.single_apply_of_row_ne (Ne.symm hy) _ _ (1 : ℂ)
  have hx : x ∘ left 1 1 = (fun _ => !v) := by
    by_contra hx
    apply h1
    exact Matrix.single_apply_of_col_ne _ _ (Ne.symm hx) (1 : ℂ)
  exact ⟨congrFun hy 0,congrFun hx 0⟩

theorem hopping_diagonal_zero (v : Bool) (x : Bits 2) : hopping v x x = 0 := by
  by_contra h
  obtain ⟨h1,h2⟩ := hopping_support v x x h
  cases v <;> simp_all

theorem hopping_flow_neighborhood (v : Bool) (t : ℝ) :
    NormedSpace.exp (t • hopping v) ∈ ExactSectorPreservation.diagonalNeighborhood := by
  intro x
  rw [PhysicalBoundaryFlows.exp_smul_square_zero _ (hopping_square_zero v)]
  simp [hopping_diagonal_zero]

theorem continuous_restrict {n : ℕ} (s : Finset (Bits n)) :
    Continuous (restrict s : QMatrix n → Matrix {i // i ∈ s} {i // i ∈ s} ℂ) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro x
  change Continuous (fun M : QMatrix n => M y.val x.val)
  exact (continuous_apply _).comp (continuous_apply _)

/-- Near-identity approximants are actual letters; their exact sector invariance
survives restricting and taking closure. -/
theorem selected_restriction_limit {G : Library} {k : ℕ} (p : Fin 2 ↪ Fin (2+k))
    (s : Finset (Bits (2+k))) {M : QMatrix 2}
    (hM : M ∈ physicalClosure G 2) (hN : M ∈ ExactSectorPreservation.diagonalNeighborhood)
    (hs : ∀ T : Gadget G 2 2, Selected G T → Preserves s (OddProjectionOverlap.place T p).matrix) :
    restrict s (liftMatrix p M) ∈ restrictionClosure G s := by
  have hc := (continuous_restrict s).comp (continuous_lift p)
  have h := image_closure_subset_closure_image hc
    (Set.mem_image_of_mem (fun A => restrict s (liftMatrix p A)) (selected_approximation hM hN))
  apply (closure_mono ?_) h
  rintro N ⟨A,⟨T,hT,c,hc,rfl⟩,rfl⟩
  refine ⟨OddProjectionOverlap.place T p,hs T hT,c,hc,?_⟩
  rw [OddProjectionOverlap.place_matrix]
  change restrict s (liftMatrix p (c • T.matrix)) = _
  rw [lift_smul,restrict_smul]

section MatrixSquare
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem square_zero_of_bit (M : Matrix ι ι ℂ) (q : ι → Bool) (v : Bool)
    (hs : ∀ y x, M y x ≠ 0 → q y = v ∧ q x = !v) : M*M=0 := by
  ext y x
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases h1 : M y z = 0
  · rw [h1,zero_mul]
  · have h2 : M z x = 0 := by
      by_contra h2
      have hq1 := (hs y z h1).2
      have hq2 := (hs z x h2).1
      cases v <;> simp_all
    rw [h2,mul_zero]

noncomputable local instance [Nonempty ι] : NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

theorem exp_smul_square_zero [Nonempty ι] (X : Matrix ι ι ℂ) (hX : X*X=0) (t : ℝ) :
    NormedSpace.exp (t • X) = 1+t • X := by
  have hsq : (t • X)^2=0 := by simp [pow_two,smul_mul_assoc,mul_smul_comm,hX]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro j hj
    have hle : 2 ≤ j := by simpa only [Finset.mem_range,not_lt] using hj
    rw [pow_eq_zero_of_le hle hsq,smul_zero]
end MatrixSquare

theorem restricted_hopping_square_zero {k : ℕ} (p : Fin 2 ↪ Fin (2+k))
    (s : Finset (Bits (2+k))) (v : Bool) :
    restrict s (liftMatrix p (hopping v)) * restrict s (liftMatrix p (hopping v)) = 0 := by
  classical
  apply square_zero_of_bit _ (fun x => x.val (p 0)) v
  intro y x h
  have he : hopping v (y.val ∘ p) (x.val ∘ p) ≠ 0 := by
    intro hz
    apply h
    simp [restrict,liftMatrix,hz]
  exact hopping_support v _ _ he

/-- The restricted flow is computed exactly using square-zero structure. No
unjustified claim that compression preserves arbitrary exponentials is used. -/
theorem restrict_hopping_exp {k : ℕ} (p : Fin 2 ↪ Fin (2+k))
    (s : Finset (Bits (2+k))) [Nonempty {i // i ∈ s}] (v : Bool) (t : ℝ) :
    restrict s (liftMatrix p (NormedSpace.exp (t • hopping v))) =
      NormedSpace.exp (t • restrict s (liftMatrix p (hopping v))) := by
  rw [PhysicalBoundaryFlows.exp_smul_square_zero _ (hopping_square_zero v),
    exp_smul_square_zero _ (restricted_hopping_square_zero p s v)]
  have hmap : liftMatrix p (1+t • hopping v) = 1+t • liftMatrix p (hopping v) := by
    rw [← lift_one p]
    classical
    ext y x
    simp only [liftMatrix,Matrix.add_apply,Matrix.smul_apply]
    split_ifs <;> simp
  rw [hmap]
  change restrict s 1 + t • restrict s (liftMatrix p (hopping v)) = _
  rw [restrict_one]

/-- Every available selected physical approximation supplies both real-time
directions of the restricted hopping flow in the actual sector closure. -/
theorem sector_hopping_flow {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    {k : ℕ} (p : Fin 2 ↪ Fin (2+k)) (s : Finset (Bits (2+k))) [Nonempty {i // i ∈ s}]
    (hs : ∀ T : Gadget G 2 2, Selected G T → Preserves s (OddProjectionOverlap.place T p).matrix)
    (v : Bool) (t : ℝ) :
    NormedSpace.exp (t • restrict s (liftMatrix p (hopping v))) ∈ restrictionClosure G s := by
  rw [← restrict_hopping_exp]
  exact selected_restriction_limit p s (hopping_flow hG hf v t) (hopping_flow_neighborhood v t) hs

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

/-- Restricted physical hopping is in a real Lie algebra of an actual relatively
closed GL subgroup whose two directions have forward sector-preserving approximants. -/
theorem sector_hopping_generator {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    {k : ℕ} (p : Fin 2 ↪ Fin (2+k)) (s : Finset (Bits (2+k))) [Nonempty {i // i ∈ s}]
    (hs : ∀ T : Gadget G 2 2, Selected G T → Preserves s (OddProjectionOverlap.place T p).matrix)
    (v : Bool) : restrict s (liftMatrix p (hopping v)) ∈
      ClosedSubgroupLie.closedMatrixLieSubalgebra (sectorGroup G s) (isClosed_sectorGroup G s) := by
  rw [ClosedSubgroupLie.mem_closedMatrixLieSubalgebra_iff]
  intro t
  exact exponential_in_reversibleCore (restrictionClosure G s) _
    (sector_hopping_flow hG hf p s hs v) t

instance sixWeightNonempty : Nonempty {i // i ∈ sixWeight} := by
  have h : 0 < sixWeight.card := by rw [sixWeight_card]; decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  exact ⟨⟨x,hx⟩⟩

instance sixOddNonempty : Nonempty {i // i ∈ sixOdd} := by
  have h : 0 < sixOdd.card := by rw [sixOdd_card]; decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  exact ⟨⟨x,hx⟩⟩

/-- No extra sector-control premise in the odd-parity branch. -/
theorem sixOdd_hopping_generator {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (p : Fin 2 ↪ Fin 6) (v : Bool) : restrict sixOdd (liftMatrix p (hopping v)) ∈
      ClosedSubgroupLie.closedMatrixLieSubalgebra (sectorGroup G sixOdd) (isClosed_sectorGroup G sixOdd) := by
  apply @sector_hopping_generator G hG hf 4 p sixOdd sixOddNonempty ?_ v
  intro T hT
  exact conserves_preserves (fun x => weight x % 2) 1 _
    (placed_parity (k := 4) T p (selected_parity hG T hT))

/-- The weight-preserving case uses exactly the paper's predicate on actual
selected letters, and no assumed Lie control. -/
theorem sixWeight_hopping_generator {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : AllSelectedWeight G) (p : Fin 2 ↪ Fin 6) (v : Bool) :
    restrict sixWeight (liftMatrix p (hopping v)) ∈
      ClosedSubgroupLie.closedMatrixLieSubalgebra (sectorGroup G sixWeight) (isClosed_sectorGroup G sixWeight) := by
  apply @sector_hopping_generator G hG hf 4 p sixWeight sixWeightNonempty ?_ v
  intro T hT
  exact conserves_preserves weight 3 _ (placed_weight (k := 4) T p (hW T hT))

end AmplitudeNorm.PhysicalSectorHopping
