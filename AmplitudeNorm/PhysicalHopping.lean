import AmplitudeNorm.SharedRailBracket
import AmplitudeNorm.OuterRailPinning

/-! The physical continuous hopping lemma, with all generator availability obtained
from the original no-coherence and unary-filter hypotheses. -/
namespace AmplitudeNorm.PhysicalHopping
open PhysicalFlowClosure PhysicalWireRelabeling PhysicalTensorFlows PhysicalBoundaryFlows
open SharedRailBracket OuterRailPinning CircuitTensor GadgetTensor
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def hopping (v : Bool) : QMatrix 2 := matrixTensor (unaryRaise v) (unaryRaise (!v))

theorem hopping_square_zero (v : Bool) : hopping v * hopping v = 0 := by
  rw [hopping,matrixTensor_mul,unaryRaise_square_zero,matrixTensor_zero_left]

@[simp] theorem hopping_adjoint (v : Bool) : (hopping v).conjTranspose = hopping (!v) := by
  calc
    _ = matrixTensor (unaryRaise v).conjTranspose (unaryRaise (!v)).conjTranspose :=
      matrixTensor_conjTranspose _ _
    _ = _ := by rw [unaryRaise_conjTranspose,unaryRaise_conjTranspose]; rfl

/-- The two literal shared-block placements are genuine physical generators. -/
theorem shared_generators {G : Library} {n : ℕ} (v : Bool) (D : QMatrix n)
    (hX : matrixTensor (unaryRaise v) D ∈ physicalLie G (1+n)) :
    sharedLeft v D ∈ physicalLie G (1+(n+1)) ∧
      sharedRight v D ∈ physicalLie G (1+(n+1)) := by
  have hL : sharedLeft v D ∈ physicalLie G (1+(n+1)) := by
    have h := tensor_identity_generator (n := 1) hX
    rw [matrixTensor_assoc_outer] at h
    exact h
  refine ⟨hL,?_⟩
  have h := permute_generator (outerSwap n) hL
  rwa [permute_outerSwap_sharedLeft] at h

/-- A positive shared diagonal coefficient produces the real hopping generator
by actual boundary pinning of the nilpotent commutator exponential. -/
theorem hopping_of_shared_block {G : Library} {n : ℕ} (v : Bool) (D : QMatrix n)
    (hX : matrixTensor (unaryRaise v) D ∈ physicalLie G (1+n))
    (b : Bits n) (r : ℝ) (hr : 0 < r)
    (hb : (D*D.conjTranspose-D.conjTranspose*D) b b = (r : ℂ)) :
    hopping v ∈ physicalLie G 2 := by
  obtain ⟨hL,hR⟩ := shared_generators v D hX
  let W := ⁅sharedLeft v D,(sharedRight v D).conjTranspose⁆
  have hW : W ∈ physicalLie G (1+(n+1)) := (physicalLie G _).lie_mem hL (adjoint_generator hR)
  have hsq : W*W=0 := bracket_shared_square_zero v D
  have hpin : pinMatrix (outerPorts n) (sharedBase b) W = r • hopping v := by
    rw [show W = _ from bracket_shared v D,pin_outer_tensor,hb]
    ext y x
    simp [hopping,Complex.real_smul]
  have hpsq : pinMatrix (outerPorts n) (sharedBase b) W *
      pinMatrix (outerPorts n) (sharedBase b) W = 0 := by
    rw [hpin]
    simp [smul_mul_assoc,mul_smul_comm,hopping_square_zero]
  have hg := pin_nilpotent_generator (outerPorts n) (sharedBase b) hW hsq hpsq
  rw [hpin] at hg
  have hs := (physicalLie G 2).smul_mem r⁻¹ hg
  simpa only [smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul] using hs

/-- No hopping premise remains: an actual unary filter without coherence provides
both oriented real hopping generators in genuine forward projective closure. -/
theorem hopping_generator {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (v : Bool) : hopping v ∈ physicalLie G 2 := by
  obtain ⟨n,X,p,hX,hp,y,x,hentry,v₀,w,k,hk,hv₀,hw⟩ := exists_first_component hG hf
  have hdec := decompose_first_of_supports hp hv₀
  have hD : matrixTensor (unaryRaise v₀) (firstSlice v₀ X) ∈ physicalLie G (1+n) := hdec ▸ hX
  obtain ⟨r,hr,he⟩ := firstSlice_pos_of_supports hp hv₀ hk hw y x hentry
  have hv := hopping_of_shared_block v₀ (firstSlice v₀ X) hD (y ∘ right 1 n) r hr he
  by_cases hev : v=v₀
  · simpa only [hev] using hv
  · have he : v = !v₀ := by
      cases v <;> cases v₀
      · exact (hev rfl).elim
      · rfl
      · rfl
      · exact (hev rfl).elim
    have hh := adjoint_generator hv
    rw [hopping_adjoint,← he] at hh
    exact hh

/-- Every real time, including inverse time, is physically approximable. -/
theorem hopping_flow {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (v : Bool) (t : ℝ) :
    NormedSpace.exp (t • hopping v) ∈ physicalClosure G 2 := hopping_generator hG hf v t

/-- The directed hopping flow on any ordered pair of live wires. -/
theorem placed_hopping_generator {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) {k : ℕ} (p : Fin 2 ↪ Fin (2+k)) (v : Bool) :
    CircuitUnitarity.liftMatrix p (hopping v) ∈ physicalLie G (2+k) :=
  lift_generator p (hopping_generator hG hf v)

end AmplitudeNorm.PhysicalHopping
