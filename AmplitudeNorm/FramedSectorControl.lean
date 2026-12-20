import AmplitudeNorm.SectorSupportedFlows
import Mathlib.Topology.Algebra.Group.Units

namespace AmplitudeNorm.FramedSectorControl
open PhysicalRestrictionClosure PhysicalFlowClosure SectorSupportedFlows SelectedSectorWords
open PhysicalSectorHopping FramedPhysicalPairing PairingMatrixAlgebra CircuitUnitarity
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

section Groups
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Change coordinates in the actual reversible group, without adding a physical gate. -/
def conjugateGroup (H : Subgroup (Matrix ι ι ℂ)ˣ) (u : (Matrix ι ι ℂ)ˣ) :
    Subgroup (Matrix ι ι ℂ)ˣ := H.comap (MulAut.conj u).toMonoidHom

theorem isClosed_conjugateGroup (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ)) (u : (Matrix ι ι ℂ)ˣ) :
    IsClosed (conjugateGroup H u : Set (Matrix ι ι ℂ)ˣ) := by
  apply hH.preimage
  change Continuous (fun w : (Matrix ι ι ℂ)ˣ => u*w*u⁻¹)
  fun_prop

noncomputable local instance [Nonempty ι] : NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

noncomputable local instance [Nonempty ι] : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℂ)

/-- Genuine relatively closed group generator transport under a fixed frame. -/
theorem conjugate_group_generator [Nonempty ι] (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ)) (u : (Matrix ι ι ℂ)ˣ)
    {X : Matrix ι ι ℂ} (hX : X ∈ ClosedSubgroupLie.closedMatrixLieSubalgebra H hH) :
    (u⁻¹ : (Matrix ι ι ℂ)ˣ) * X * (u : Matrix ι ι ℂ) ∈
      ClosedSubgroupLie.closedMatrixLieSubalgebra (conjugateGroup H u) (isClosed_conjugateGroup H hH u) := by
  rw [ClosedSubgroupLie.mem_closedMatrixLieSubalgebra_iff] at hX ⊢
  intro t
  obtain ⟨w,hw,he⟩ := hX t
  refine ⟨u⁻¹*w*u,?_,?_⟩
  · change u*(u⁻¹*w*u)*u⁻¹ ∈ H
    simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,mul_inv_cancel_left,
      mul_inv_cancel,one_mul,mul_one] using hw
  · have hs : t • ((u⁻¹ : (Matrix ι ι ℂ)ˣ) * X * (u : Matrix ι ι ℂ)) =
        (u⁻¹ : (Matrix ι ι ℂ)ˣ) * (t • X) * (u : Matrix ι ι ℂ) := by
      simp [smul_mul_assoc,mul_smul_comm]
    rw [hs,NormedSpace.exp_units_conj',Units.val_mul,Units.val_mul,he]
end Groups

noncomputable def sectorFrameUnit (D : DiagonalUnaryFrame) {n : ℕ} (s : Finset (Bits n)) :
    (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ where
  val := Matrix.diagonal (fun x => D.tensorEntry x.val)
  inv := Matrix.diagonal (fun x => star (D.tensorEntry x.val))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [D.tensorEntry_mul_star]
    exact Matrix.diagonal_one
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [D.star_mul_tensorEntry]
    exact Matrix.diagonal_one

noncomputable def framedSectorGroup (D : DiagonalUnaryFrame) (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    Subgroup (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ :=
  conjugateGroup (sectorGroup G s) (sectorFrameUnit D s)

theorem framedSectorGroup_closed (D : DiagonalUnaryFrame) (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    IsClosed (framedSectorGroup D G s : Set (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ) :=
  isClosed_conjugateGroup _ (isClosed_sectorGroup G s) _

theorem restrict_frame {n : ℕ} (D : DiagonalUnaryFrame) (s : Finset (Bits n)) (M : QMatrix n) :
    ((sectorFrameUnit D s)⁻¹ : (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ) * restrict s M *
      (sectorFrameUnit D s : Matrix {i // i ∈ s} {i // i ∈ s} ℂ) = restrict s (D.conjugate M) := by
  change Matrix.diagonal (fun x : {i // i ∈ s} => star (D.tensorEntry x.val)) * restrict s M *
    Matrix.diagonal (fun x => D.tensorEntry x.val) = _
  ext y x
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,restrict,DiagonalUnaryFrame.conjugate]

/-- Local oriented flows enter the actual closed sector group in their common frame. -/
theorem framed_restriction_generator {G : Library} (D : DiagonalUnaryFrame)
    {X Y : QMatrix 2} (hY : Y ∈ physicalLie G 2) (hframe : D.conjugate Y=X)
    {v : Bool} (ho : Oriented v X) {k : ℕ} (p : Fin 2 ↪ Fin (2+k))
    (s : Finset (Bits (2+k))) [Nonempty {i // i ∈ s}]
    (hs : ∀ T : Gadget G 2 2, Selected G T → Preserves s (OddProjectionOverlap.place T p).matrix) :
    restrict s (liftMatrix p X) ∈ ClosedSubgroupLie.closedMatrixLieSubalgebra
      (framedSectorGroup D G s) (framedSectorGroup_closed D G s) := by
  have hYo : Oriented v Y := by
    intro y x hy
    apply ho y x
    intro hz
    apply hy
    rw [D.entry_of_conjugate Y y x,hframe,hz,mul_zero,zero_mul]
  have hr := restriction_generator hY hYo p s hs
  have hc := conjugate_group_generator (sectorGroup G s) (isClosed_sectorGroup G s) (sectorFrameUnit D s) hr
  rw [restrict_frame,D.conjugate_lift,hframe] at hc
  exact hc

/-- In the pairing branch, original physical words preserve the odd sector exactly,
while their framed restrictions contain both real hopping and pairing generators. -/
theorem sixOdd_real_controls {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : ¬ AllSelectedWeight G) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧ D.entry false=1 ∧
      (∀ p : Fin 2 ↪ Fin 6, ∀ v : Bool, restrict sixOdd (liftMatrix p (PhysicalHopping.hopping v)) ∈
        ClosedSubgroupLie.closedMatrixLieSubalgebra (framedSectorGroup D G sixOdd) (framedSectorGroup_closed D G sixOdd)) ∧
      (∀ p : Fin 2 ↪ Fin 6, ∀ v : Bool, restrict sixOdd (liftMatrix p (pairing v)) ∈
        ClosedSubgroupLie.closedMatrixLieSubalgebra (framedSectorGroup D G sixOdd) (framedSectorGroup_closed D G sixOdd)) := by
  obtain ⟨D,hDa,hD0,hpair,hhop⟩ := exists_real_pairing_frame hG hf hW
  have hs (p : Fin 2 ↪ Fin 6) (T : Gadget G 2 2) (hT : Selected G T) :
      Preserves sixOdd (OddProjectionOverlap.place (k := 4) T p).matrix := by
    apply conserves_preserves (n := 6) (fun x => weight x % 2) 1
    exact placed_parity (k := 4) T p (selected_parity hG T hT)
  refine ⟨D,hDa,hD0,?_,?_⟩
  · intro p v
    obtain ⟨Y,hY,he⟩ := (mem_framedLie D G 2 _).mp (hhop v)
    exact @framed_restriction_generator G D _ Y hY he v (hopping_support v) 4 p sixOdd sixOddNonempty (hs p)
  · intro p v
    obtain ⟨Y,hY,he⟩ := (mem_framedLie D G 2 _).mp (hpair v)
    apply @framed_restriction_generator G D _ Y hY he v ?_ 4 p sixOdd sixOddNonempty (hs p)
    intro y x hy
    have h1 : SharedRailBracket.unaryRaise v (y ∘ CircuitTensor.left 1 1) (x ∘ CircuitTensor.left 1 1) ≠ 0 :=
      left_ne_zero_of_mul hy
    have hry : y ∘ CircuitTensor.left 1 1 = (fun _ => v) := by
      by_contra hh
      exact h1 (Matrix.single_apply_of_row_ne (Ne.symm hh) _ _ (1 : ℂ))
    have hrx : x ∘ CircuitTensor.left 1 1 = (fun _ => !v) := by
      by_contra hh
      exact h1 (Matrix.single_apply_of_col_ne _ _ (Ne.symm hh) (1 : ℂ))
    exact ⟨congrFun hry 0,congrFun hrx 0⟩

end AmplitudeNorm.FramedSectorControl
