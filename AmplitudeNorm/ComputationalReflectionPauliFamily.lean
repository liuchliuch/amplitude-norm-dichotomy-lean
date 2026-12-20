import AmplitudeNorm.ComputationalReflectionReference
import AmplitudeNorm.ComputationalReflectionFrame

/-! One algebraic diagonal unary frame sends every actual computational
reflection to a literal Pauli, uniformly in circuit width and placements. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitUnitarity ComputationalReflectionFrame
open scoped BigOperators

 theorem basisZ_square {n : ℕ} (i : Fin n) : basisZ i*basisZ i=1 := by
  rw [basisZ,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  ext x
  cases hx : x i <;> simp [hx]

 theorem circuit_reflection_square {G : Library} {n : ℕ} (U : Circuit G n) (i : Fin n) :
    (U.eval*basisZ i*U.eval.conjTranspose)*(U.eval*basisZ i*U.eval.conjTranspose)=1 := by
  calc
    _ = U.eval*(basisZ i*(U.eval.conjTranspose*U.eval)*basisZ i)*U.eval.conjTranspose := by noncomm_ring
    _ = 1 := by rw [circuit_left_unitary,Matrix.mul_one,basisZ_square,Matrix.mul_one,circuit_right_unitary]

 theorem circuit_structure_succ {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (n+1)) (i : Fin (n+1)) :
    ∃ v, parity v=false ∧ WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v := by
  have he : n+1=1+n := Nat.add_comm n 1
  revert U i
  rw [he]
  intro U i
  exact circuit_reflection_structure hcoh hf hn U i

 theorem frame_bits_of_reference_ratios {n : ℕ} (q η : ℂ) (hq : q ≠ 0) (hη : η^2=q⁻¹)
    (v : Bits n) (r : Fin n → ℂ)
    (hr : ∀ j, if v j then r j=q ∨ r j= -q else r j=1 ∨ r j= -1) :
    ∃ b : Bits n, ∀ j, r j*(if v j then η^2 else 1)=if b j then (-1 : ℂ) else 1 := by
  have hex (j : Fin n) : ∃ b : Bool,
      r j*(if v j then η^2 else 1)=if b then (-1 : ℂ) else 1 := by
    have h := hr j
    cases hv : v j
    · simp only [hv,Bool.false_eq_true,ite_false] at h ⊢
      rcases h with h | h
      · exact ⟨false,by simp [h]⟩
      · exact ⟨true,by simp [h]⟩
    · simp only [hv,ite_true] at h ⊢
      rcases h with h | h
      · exact ⟨false,by simp [h,hη,hq]⟩
      · exact ⟨true,by simp [h,hη,hq]⟩
  choose b hb using hex
  exact ⟨b,hb⟩

/-- The entire circuit reflection family has one common algebraic diagonal
Pauli frame, derived solely from the original computational compact branch. -/
theorem common_circuit_reflection_frame {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ n, ∀ U : Circuit (DaggerLibrary.library G) n, ∀ i : Fin n,
        IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)) := by
  obtain ⟨n,V,k,w,g,q,hgm,hg,hw,hqm,hqa,hq⟩ := exists_reference_axis hcoh hf hn
  obtain ⟨η,hη,hηa,hηq⟩ := exists_algebraic_frame_phase q hqm hqa
  have hqn : q ≠ 0 := by intro h; simp [h] at hqm
  refine ⟨commonFrame η hη,commonFrame_algebraic η hη hηa,?_⟩
  intro m U i
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨v,hpar,f,hfm,he⟩ := circuit_structure_succ hcoh hf hn U i
    obtain ⟨r,hr,hfactor⟩ := coefficients_in_reference_pair hcoh hf hn U i v f hfm he
      V k w g hgm hg hw q hq
    obtain ⟨b,hb⟩ := frame_bits_of_reference_ratios q η hqn hηq v r hr
    apply framed_reflection_isPauli _ (circuit_reflection_square U i) η hη (f (fun _ => false)) r v b hb
    intro y x
    rw [he,hfactor]

end AmplitudeNorm.ComputationalReflection
