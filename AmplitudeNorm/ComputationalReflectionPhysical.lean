import AmplitudeNorm.ComputationalReflectionAlgebra
import AmplitudeNorm.ComputationalReflectionTranslation

/-! Actual computational projectors make the coordinate reflection tests
physical. Fixed XOR structure is derived from original library assumptions. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CompactFlatState CompactPositiveProjection PhysicalDiagonalFilters
open scoped BigOperators

def flipBit {n : ℕ} (i : Fin n) : Equiv.Perm (Bits n) where
  toFun x := Function.update x i (!(x i))
  invFun x := Function.update x i (!(x i))
  left_inv x := by
    ext j
    by_cases h : j=i <;> simp [h]
  right_inv x := by
    ext j
    by_cases h : j=i <;> simp [h]

def basisProjection {n : ℕ} (i : Fin n) (b : Bool) : QMatrix n :=
  Matrix.diagonal (fun x => if x i=b then 1 else 0)

 theorem basisProjection_half_trace {n : ℕ} (i : Fin n) (b : Bool) :
    (basisProjection i b).trace=(1 : QMatrix n).trace/2 := by
  have hp (x : Bits n) :
      (if x i=false then (1 : ℂ) else 0)+(if x i=true then 1 else 0)=1 := by
    cases hx : x i <;> simp
  have he : (∑ x : Bits n,if x i=false then (1 : ℂ) else 0) =
      ∑ x : Bits n,if x i=true then 1 else 0 := by
    have h := Equiv.sum_comp (flipBit i) (fun x : Bits n => if x i=false then (1 : ℂ) else 0)
    simpa [flipBit] using h.symm
  have hs : (∑ x : Bits n,if x i=false then (1 : ℂ) else 0)+
      (∑ x : Bits n,if x i=true then (1 : ℂ) else 0) = Fintype.card (Bits n) := by
    rw [← Finset.sum_add_distrib]
    simp only [hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  simp only [basisProjection,Matrix.trace_diagonal,Matrix.trace_one]
  cases b
  · linear_combination (1/2 : ℂ)*hs + (1/2 : ℂ)*he
  · linear_combination (1/2 : ℂ)*hs - (1/2 : ℂ)*he

 theorem basisProjection_hermitian {n : ℕ} (i : Fin n) (b : Bool) :
    (basisProjection i b).IsHermitian := by
  change (basisProjection i b).conjTranspose=basisProjection i b
  simp only [basisProjection,Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  split_ifs <;> simp_all

 theorem basisProjection_idempotent {n : ℕ} (i : Fin n) (b : Bool) :
    basisProjection i b*basisProjection i b=basisProjection i b := by
  rw [basisProjection,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp_all

 theorem basisProjection_complement {n : ℕ} (i : Fin n) :
    basisProjection i true=1-basisProjection i false := by
  ext x y
  by_cases hxy : x=y
  · subst y
    cases hx : x i <;> simp [basisProjection,Matrix.sub_apply,hx]
  · simp [basisProjection,Matrix.sub_apply,hxy]

 theorem basisProjection_reflection {n : ℕ} (i : Fin n) :
    reflection (basisProjection i false)=basisZ i := by
  ext x y
  by_cases hxy : x=y
  · subst y
    cases hx : x i <;> norm_num [reflection,basisProjection,basisZ,Matrix.sub_apply,Matrix.add_apply,hx]
  · simp [reflection,basisProjection,basisZ,Matrix.sub_apply,hxy]

/-- A selected computational projector is a genuine prepare/effect gadget. -/
def basisProjector (G : Library) {n : ℕ} (i : Fin (1+n)) (b : Bool) :
    Gadget G (1+n) (1+n) := placeUnary (bitProjector G b) (wirePort i)

 theorem basisProjector_matrix (G : Library) {n : ℕ} (i : Fin (1+n)) (b : Bool) :
    (basisProjector G i b).matrix=basisProjection i b := by
  rw [basisProjector,placeUnary_diagonal _ _ _ (bitProjector_matrix G b)]
  rfl

 theorem half_trace_of_half_diagonal {n : ℕ} (P : QMatrix n)
    (hd : ∀ x, P x x=(1/2 : ℂ)) : P.trace=(1 : QMatrix n).trace/2 := by
  simp [Matrix.trace,Matrix.diag,hd]
  ring

 theorem quarter_overlap_of_half_diagonal {n : ℕ} (P : QMatrix n)
    (hd : ∀ x, P x x=(1/2 : ℂ)) (i : Fin n) :
    (P*basisProjection i false).trace=(1 : QMatrix n).trace/4 := by
  have he : (P*basisProjection i false).trace=(1/2 : ℂ)*(basisProjection i false).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,basisProjection,Matrix.mul_diagonal,
      Matrix.diagonal_apply_eq,hd,Finset.mul_sum]
  rw [he,basisProjection_half_trace]
  ring

/-- Every nondiagonal actual half-projector has a fixed nonzero XOR
translation. The commutation signs come from actual positive compositions. -/
theorem physical_reflection_translation {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (P C : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hC : C.matrix=1-P.matrix) (hh : P.matrix.IsHermitian)
    (hi : P.matrix*P.matrix=P.matrix) (hnd : ¬Diagonal P.matrix) :
    ∃ v : Bits (1+n), v ≠ (fun _ => false) ∧ WeightedTranslation (reflection P.matrix) v := by
  obtain ⟨hp,hc⟩ := complementary_positive P.matrix hh hi
  have hfp := gadget_flat hcoh hf hn P
  have hfc : MatrixFlat (1-P.matrix) := by simpa only [hC] using gadget_flat hcoh hf hn C
  have hd := diagonal_half P.matrix hp hc hfp hfc hnd
  have htr := half_trace_of_half_diagonal P.matrix hd
  have hsign (i : Fin (1+n)) :
      reflection P.matrix*basisZ i=basisZ i*reflection P.matrix ∨
      reflection P.matrix*basisZ i=-(basisZ i*reflection P.matrix) := by
    have h := ComputationalReflectionAlgebra.physical_reflection_dichotomy hcoh hf hn P
      (basisProjector _ i false) (basisProjector _ i true)
      (by rw [basisProjector_matrix,basisProjector_matrix,basisProjection_complement])
      hh (by rw [basisProjector_matrix]; exact basisProjection_hermitian i false)
      hi (by rw [basisProjector_matrix]; exact basisProjection_idempotent i false)
      htr (by rw [basisProjector_matrix]; exact quarter_overlap_of_half_diagonal P.matrix hd i)
    have hR : basisProjection i false+basisProjection i false-1=basisZ i :=
      basisProjection_reflection i
    simpa only [two_smul,basisProjector_matrix,hR,reflection] using h
  have hu : (reflection P.matrix).conjTranspose*reflection P.matrix=1 := by
    rw [(reflection_hermitian P.matrix hh).eq,reflection_square P.matrix hi]
  obtain ⟨v,hv⟩ := weighted_translation_of_commute_or_anticommute (reflection P.matrix) hu hsign
  exact ⟨v,weighted_translation_nonzero _ v hv
    (reflection_diagonal_zero P.matrix hp hc hfp hfc hnd),hv⟩


 theorem quarter_overlap_of_orthogonal_reflections {n : ℕ} (P Q : QMatrix n)
    (hP : P.trace=(1 : QMatrix n).trace/2)
    (hQ : Q.trace=(1 : QMatrix n).trace/2)
    (hz : (reflection P*reflection Q).trace=0) :
    (P*Q).trace=(1 : QMatrix n).trace/4 := by
  simp only [reflection,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_add] at hz
  rw [hP,hQ] at hz
  linear_combination (1/4 : ℂ)*hz

/-- Distinct translations commute or anticommute, including translation zero
for diagonal reflections, whenever the genuine projectors have half trace. -/
theorem physical_distinct_translation_dichotomy {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (P Q D : Gadget (DaggerLibrary.library G) n n) (hD : D.matrix=1-Q.matrix)
    (hP : P.matrix.IsHermitian) (hQ : Q.matrix.IsHermitian)
    (hPP : P.matrix*P.matrix=P.matrix) (hQQ : Q.matrix*Q.matrix=Q.matrix)
    (htrP : P.matrix.trace=(1 : QMatrix n).trace/2)
    (htrQ : Q.matrix.trace=(1 : QMatrix n).trace/2)
    {v w : Bits n} (hv : WeightedTranslation (reflection P.matrix) v)
    (hw : WeightedTranslation (reflection Q.matrix) w) (hne : v ≠ w) :
    reflection P.matrix*reflection Q.matrix=reflection Q.matrix*reflection P.matrix ∨
    reflection P.matrix*reflection Q.matrix=-(reflection Q.matrix*reflection P.matrix) := by
  have ht := quarter_overlap_of_orthogonal_reflections P.matrix Q.matrix htrP htrQ
    (distinct_translation_trace_zero hv hw hne)
  simpa only [two_smul,reflection] using
    ComputationalReflectionAlgebra.physical_reflection_dichotomy hcoh hf hn
      P Q D hD hP hQ hPP hQQ htrP ht

end AmplitudeNorm.ComputationalReflection
