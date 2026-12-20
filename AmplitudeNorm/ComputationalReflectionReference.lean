import AmplitudeNorm.ComputationalReflectionCommonRatios
import AmplitudeNorm.FixedField

/-! A nonmonomial native gate supplies a genuine changed reference axis. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement FilteredCircuitProbabilities OddProjectionSeed
open PhysicalOddExistence

 theorem basisZ_complement_form {n : ℕ} (i : Fin n) :
    basisZ i=1-basisProjection i true-basisProjection i true := by
  ext x y
  by_cases hxy : x=y
  · subst y
    cases hx : x i <;> norm_num [basisZ,basisProjection,Matrix.sub_apply,hx]
  · simp [basisZ,basisProjection,Matrix.sub_apply,Matrix.diagonal_apply,hxy]

 theorem exists_nonmonomial_positive_width {G : Library} (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    ∃ n, ∃ C : Circuit (DaggerLibrary.library G) (1+n), ¬IsMonomial C.eval := by
  push Not at hn
  obtain ⟨g,hg⟩ := hn
  have hex : ∃ N, ∃ C : Circuit (DaggerLibrary.library G) N, ¬IsMonomial C.eval := by
    refine ⟨G.arity g,DaggerLibrary.embedCircuit (nativeCircuit G g),?_⟩
    simpa only [DaggerLibrary.embedCircuit_eval,nativeCircuit_eval] using hg
  obtain ⟨N,C,hC⟩ := hex
  cases N with
  | zero =>
    obtain ⟨x,y,z,hyz,hy,hz⟩ := exists_two_column_entries C hC
    exact (hyz (Subsingleton.elim _ _)).elim
  | succ n =>
    refine ⟨n,?_⟩
    have h : ∃ C : Circuit (DaggerLibrary.library G) (n+1), ¬IsMonomial C.eval := ⟨C,hC⟩
    rw [Nat.add_comm n 1] at h
    exact h

 theorem exists_nonzero_circuit_translation {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    ∃ n, ∃ U : Circuit (DaggerLibrary.library G) (n+1), ∃ i : Fin (n+1), ∃ v : Bits (n+1),
      v ≠ (fun _ => false) ∧ WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v := by
  obtain ⟨n,C,hC⟩ := exists_nonmonomial_positive_width hn
  obtain ⟨i,y,z,hyz,hp⟩ := exists_projector_offdiagonal C hC
  let V := DaggerLibrary.daggerCircuit C
  obtain ⟨v,hpar,hv⟩ := circuit_reflection_structure hcoh hf hn V i
  have hR : V.eval*basisZ i*V.eval.conjTranspose=
      1-(projectorGadget C i).matrix-(projectorGadget C i).matrix := by
    simp only [V,DaggerLibrary.daggerCircuit_eval,Matrix.conjTranspose_conjTranspose,
      basisZ_complement_form,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,circuit_left_unitary]
    rw [projectorGadget_matrix]
    rfl
  have hr : (V.eval*basisZ i*V.eval.conjTranspose) y z ≠ 0 := by
    intro hz
    rw [hR] at hz
    simp only [Matrix.sub_apply,Matrix.one_apply,if_neg hyz] at hz
    apply hp
    linear_combination (-1/2 : ℂ)*hz
  have hne : v ≠ (fun _ => false) := by
    intro he
    have h := hv.support hr
    apply hyz
    simpa only [he,translate_false] using h
  refine ⟨n,?_⟩
  have hex : ∃ U : Circuit (DaggerLibrary.library G) (1+n), ∃ i : Fin (1+n), ∃ v : Bits (1+n),
      v ≠ (fun _ => false) ∧ WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v := ⟨V,i,v,hne,hv⟩
  rw [Nat.add_comm 1 n] at hex
  exact hex

 theorem circuit_reflection_isAlgebraic {G : Library} {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) n) (i : Fin n) (y x : Bits n) :
    IsAlgebraic ℚ ((U.eval*basisZ i*U.eval.conjTranspose) y x) := by
  apply (DaggerLibrary.library G).isAlgebraic_of_mem_fixedField
  rw [← DaggerLibrary.daggerCircuit_eval U,Matrix.mul_apply]
  apply (DaggerLibrary.library G).fixedField.sum_mem
  intro z hz
  apply (DaggerLibrary.library G).fixedField.mul_mem
  · rw [Matrix.mul_apply]
    apply (DaggerLibrary.library G).fixedField.sum_mem
    intro w hw
    apply (DaggerLibrary.library G).fixedField.mul_mem (U.eval_mem_fixedField y w)
    simp only [basisZ,Matrix.diagonal_apply]
    split_ifs
    · exact (DaggerLibrary.library G).fixedField.neg_mem ((DaggerLibrary.library G).fixedField.one_mem)
    · exact (DaggerLibrary.library G).fixedField.one_mem
    · exact (DaggerLibrary.library G).fixedField.zero_mem
  · exact (DaggerLibrary.daggerCircuit U).eval_mem_fixedField z x

/-- One actual changed leading axis and its algebraic unit ratio can be fixed
once for the entire library. -/
theorem exists_reference_axis {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    ∃ n, ∃ U : Circuit (DaggerLibrary.library G) (n+1), ∃ i : Fin (n+1),
    ∃ v : Bits (n+1), ∃ f : Bits (n+1) → ℂ, ∃ q : ℂ,
      (∀ x, Complex.normSq (f x)=1) ∧
      (∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0) ∧
      v 0=true ∧ Complex.normSq q=1 ∧ IsAlgebraic ℚ q ∧
      ∀ x, f (Fin.cons true x)=q*f (Fin.cons false x) := by
  obtain ⟨n,U,i,v,hvn,f,hfm,he⟩ := exists_nonzero_circuit_translation hcoh hf hn
  obtain ⟨j,hj⟩ : ∃ j, v j=true := by
    by_contra h
    push Not at h
    apply hvn
    ext j
    exact Bool.eq_false_of_not_eq_true (h j)
  let U' := embed (Equiv.swap 0 j).toEmbedding U
  let v' := v ∘ Equiv.swap 0 j
  let f' := fun x : Bits (n+1) => f (x ∘ Equiv.swap 0 j)
  have he' := placed_swap_coefficients U i j v f he
  have hm' : ∀ x, Complex.normSq (f' x)=1 := fun x => hfm _
  have hv' : WeightedTranslation (U'.eval*basisZ ((Equiv.swap 0 j) i)*U'.eval.conjTranspose) v' :=
    ⟨f',hm',he'⟩
  have hp := circuit_translation_even_any hcoh hf hn U' ((Equiv.swap 0 j) i) v' hv'
  have h0 : v' 0=true := by simpa [v'] using hj
  obtain ⟨q,hqm,hq⟩ := changed_head_ratio hcoh hf hn U' ((Equiv.swap 0 j) i) v' f' hm' he' hp h0
  refine ⟨n,U',((Equiv.swap 0 j) i),v',f',q,hm',he',h0,hqm,?_,hq⟩
  have hfa (x : Bits (n+1)) : IsAlgebraic ℚ (f' x) := by
    have h := circuit_reflection_isAlgebraic U' ((Equiv.swap 0 j) i) (translate v' x) x
    have hh := he' (translate v' x) x
    rw [if_pos rfl] at hh
    rwa [hh] at h
  let z : Bits n := fun _ => false
  have hfn : f' (Fin.cons false z) ≠ 0 := by
    intro h; have hh := hm' (Fin.cons false z); simp [h] at hh
  have heq : q=f' (Fin.cons true z)/f' (Fin.cons false z) :=
    (eq_div_iff hfn).mpr (hq z).symm
  rw [heq]
  rw [div_eq_mul_inv]
  exact (hfa _).mul (hfa _).inv

end AmplitudeNorm.ComputationalReflection
