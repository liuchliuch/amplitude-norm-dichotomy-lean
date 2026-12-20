import AmplitudeNorm.ComputationalReflectionPairReflection
import AmplitudeNorm.ComputationalReflectionNormalizer

/-! Computational compact rigidity, without extra synthesis or coordinate
assumptions: every native matrix is monomial, or all native gates share one
algebraic diagonal unary Clifford frame. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement PauliCentralizer PauliAlgebra
open PauliGeneratorClosure CliffordFrameAlgebraic ComputationalReflectionNormalizer

 theorem extend_single_bit {d n : ℕ} (p : Fin d ↪ Fin n) (i : Fin d) :
    extendBits p (singleBit i)=singleBit (p i) := by
  classical
  ext j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨k,rfl⟩ := hj
    simp [singleBit,p.injective.eq_iff]
  · have hne : j ≠ p i := by intro he; exact hj ⟨i,he.symm⟩
    simp [extend_off _ _ _ hj,singleBit,hne]

 theorem circuit_pair_images {G : Library} (D : DiagonalUnaryFrame)
    (hD : ∀ n, ∀ U : Circuit G n, ∀ i : Fin n,
      IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)))
    {m : ℕ} (V : Circuit G (m+1)) (k : Fin (m+1)) (v : Bits (m+1))
    (hv : WeightedTranslation (V.eval*basisZ k*V.eval.conjTranspose) v) (h0 : v 0=true)
    {d : ℕ} (U : Circuit G d) (i : Fin d) :
    ∃ n, ∃ p : Fin d ↪ Fin n, ∃ j : Fin n,
      j ∉ Set.range p ∧ IsPauli (liftMatrix p (D.conjugate U.eval) *
        (X (extendBits p (singleBit i))*X (singleBit j)) *
        (liftMatrix p (D.conjugate U.eval)).conjTranspose) := by
  let p : Fin d ↪ Fin ((d+1)+m) := (left d 1).trans (left (d+1) m)
  let j : Fin ((d+1)+m) := left (d+1) m (Fin.last d)
  have hj : j ∉ Set.range p := by
    rintro ⟨k,hk⟩
    have he : left d 1 k=Fin.last d := (left (d+1) m).injective hk
    have hev := congrArg Fin.val he
    simp only [left,Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_last] at hev
    omega
  refine ⟨(d+1)+m,p,j,hj,?_⟩
  have h := framed_pair_X_image D hD V k v hv h0
    (left d 1 i) (Fin.last d) (embed p U)
  rw [embed_eval,D.conjugate_lift] at h
  rw [extend_single_bit, X_xor]
  exact h

 theorem circuit_isClifford_of_reference {G : Library} (D : DiagonalUnaryFrame)
    (hD : ∀ n, ∀ U : Circuit G n, ∀ i : Fin n,
      IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)))
    {m : ℕ} (V : Circuit G (m+1)) (k : Fin (m+1)) (v : Bits (m+1))
    (hv : WeightedTranslation (V.eval*basisZ k*V.eval.conjTranspose) v) (h0 : v 0=true)
    {d : ℕ} (U : Circuit G d) : IsClifford (D.conjugate U.eval) := by
  apply isClifford_of_pair_images _
    (conjugate_left_unitary D _ (circuit_left_unitary U)) _
    (framed_circuit_Z_image D hD U) (circuit_pair_images D hD V k v hv h0 U)
  rw [← conjugate_star,← D.conjugate_mul,circuit_right_unitary,D.conjugate_one]

/-- The nonmonomial computational compact branch has one algebraic frame for
all circuits, not only the native gate list. -/
theorem common_clifford_frame {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ n, ∀ U : Circuit (DaggerLibrary.library G) n, IsClifford (D.conjugate U.eval) := by
  obtain ⟨D,hDa,hD⟩ := common_circuit_reflection_frame hcoh hf hn
  obtain ⟨m,V,k,v,f,q,hfm,hfcoef,h0,hqm,hqa,hq⟩ := exists_reference_axis hcoh hf hn
  refine ⟨D,hDa,?_⟩
  intro n U
  exact circuit_isClifford_of_reference D hD V k v ⟨f,hfm,hfcoef⟩ h0 U

 theorem hasCommonDiagonalCliffordFrame {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    G.HasCommonDiagonalCliffordFrame := by
  obtain ⟨D,hDa,hD⟩ := common_clifford_frame hcoh hf hn
  refine ⟨D,?_⟩
  intro g
  simpa only [DaggerLibrary.embedCircuit_eval,PhysicalOddExistence.nativeCircuit_eval] using
    hD (G.arity g) (DaggerLibrary.embedCircuit (PhysicalOddExistence.nativeCircuit G g))

/-- The computational no-filter branch is exhausted by monomial libraries
and a common diagonal Clifford frame. -/
theorem monomial_or_commonFrame {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) :
    (∀ g, IsMonomial (G.matrix g)) ∨ G.HasCommonDiagonalCliffordFrame := by
  classical
  by_cases hn : ∀ g, IsMonomial (G.matrix g)
  · exact Or.inl hn
  · exact Or.inr (hasCommonDiagonalCliffordFrame hcoh hf hn)

end AmplitudeNorm.ComputationalReflection
