import AmplitudeNorm.FramedPhysicalPairing

namespace AmplitudeNorm.SectorSupportedFlows
open PhysicalFlowClosure PhysicalRestrictionClosure PhysicalSectorHopping SelectedSectorWords
open CircuitUnitarity
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A fixed oriented change on one rail makes every compression square-zero. -/
def Oriented (v : Bool) (X : QMatrix 2) : Prop := ∀ y x, X y x ≠ 0 → y 0=v ∧ x 0= !v

theorem diagonal_zero {v : Bool} {X : QMatrix 2} (h : Oriented v X) (x : Bits 2) : X x x=0 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := h x x hn
  cases v <;> simp_all

theorem restricted_square_zero {v : Bool} {X : QMatrix 2} (hX : Oriented v X)
    {k : ℕ} (p : Fin 2 ↪ Fin (2+k)) (s : Finset (Bits (2+k))) :
    restrict s (liftMatrix p X) * restrict s (liftMatrix p X)=0 := by
  classical
  apply square_zero_of_bit _ (fun y => y.val (p 0)) v
  intro y x h
  have he : X (y.val ∘ p) (x.val ∘ p) ≠ 0 := by
    intro hz
    apply h
    simp [restrict,liftMatrix,hz]
  exact hX _ _ he

theorem restrict_exp {v : Bool} {X : QMatrix 2} (hX : Oriented v X)
    {k : ℕ} (p : Fin 2 ↪ Fin (2+k)) (s : Finset (Bits (2+k)))
    [Nonempty {i // i ∈ s}] (t : ℝ) :
    restrict s (liftMatrix p (NormedSpace.exp (t • X))) =
      NormedSpace.exp (t • restrict s (liftMatrix p X)) := by
  rw [exp_smul_square_zero _ (square_zero_of_bit X (fun x => x 0) v hX),
    exp_smul_square_zero _ (restricted_square_zero hX p s)]
  have hmap : liftMatrix p (1+t • X) = 1+t • liftMatrix p X := by
    rw [← lift_one p]
    classical
    ext y x
    simp only [liftMatrix,Matrix.add_apply,Matrix.smul_apply]
    split_ifs <;> simp
  rw [hmap]
  change restrict s 1 + t • restrict s (liftMatrix p X) = _
  rw [restrict_one]

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

/-- Exact-sector generator availability from an actual oriented local flow. -/
theorem restriction_generator {G : Library} {v : Bool} {X : QMatrix 2}
    (hX : X ∈ physicalLie G 2) (ho : Oriented v X)
    {k : ℕ} (p : Fin 2 ↪ Fin (2+k)) (s : Finset (Bits (2+k))) [Nonempty {i // i ∈ s}]
    (hs : ∀ T : Gadget G 2 2, Selected G T → Preserves s (OddProjectionOverlap.place T p).matrix) :
    restrict s (liftMatrix p X) ∈
      ClosedSubgroupLie.closedMatrixLieSubalgebra (sectorGroup G s) (isClosed_sectorGroup G s) := by
  have hflow : ClosedSubgroupLie.IsGenerator (restrictionClosure G s) (restrict s (liftMatrix p X)) := by
    intro t
    rw [← restrict_exp ho p s]
    apply selected_restriction_limit p s (hX t) ?_ hs
    intro x
    rw [exp_smul_square_zero _ (square_zero_of_bit X (fun x => x 0) v ho)]
    simp [diagonal_zero ho]
  rw [ClosedSubgroupLie.mem_closedMatrixLieSubalgebra_iff]
  intro t
  exact exponential_in_reversibleCore _ _ hflow t

end AmplitudeNorm.SectorSupportedFlows
