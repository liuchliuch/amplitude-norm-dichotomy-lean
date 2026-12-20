import AmplitudeNorm.ComputationalReflectionStructure

/-! Coordinate commutation signs force one fixed XOR translation, with
unit-modulus weights. This is a mathematical structure theorem, not a gate. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open scoped BigOperators

def basisZ {n : ℕ} (i : Fin n) : QMatrix n :=
  Matrix.diagonal (fun x => if x i then -1 else 1)

def translate {n : ℕ} (v x : Bits n) : Bits n := fun i => Bool.xor (v i) (x i)

def WeightedTranslation {n : ℕ} (M : QMatrix n) (v : Bits n) : Prop :=
  ∃ f : Bits n → ℂ, (∀ x, Complex.normSq (f x)=1) ∧
    ∀ y x, M y x = if y=translate v x then f x else 0

 theorem support_translation {n : ℕ} (M : QMatrix n) (v : Bits n)
    (hs : ∀ i, M*basisZ i = if v i then -(basisZ i*M) else basisZ i*M)
    {x y : Bits n} (hxy : M y x ≠ 0) : y=translate v x := by
  funext i
  have he := congrArg (fun A : QMatrix n => A y x) (hs i)
  simp only [basisZ,Matrix.mul_diagonal] at he
  cases hv : v i <;> cases hx : x i <;> cases hy : y i <;>
    simp only [hv,hx,hy,Bool.false_eq_true,ite_false,ite_true,Matrix.neg_apply,
      Matrix.diagonal_mul,mul_one,mul_neg,one_mul,neg_mul] at he
  all_goals simp only [translate,hv,hx,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true]
  all_goals apply False.elim; apply hxy
  all_goals first | linear_combination (1/2 : ℂ)*he | linear_combination (-1/2 : ℂ)*he

 theorem weighted_translation_of_signs {n : ℕ} (M : QMatrix n) (v : Bits n)
    (hu : M.conjTranspose*M=1)
    (hs : ∀ i, M*basisZ i = if v i then -(basisZ i*M) else basisZ i*M) :
    WeightedTranslation M v := by
  refine ⟨fun x => M (translate v x) x,?_,?_⟩
  · intro x
    have hsum := unitary_column_mass M hu x
    rw [Finset.sum_eq_single (translate v x)] at hsum
    · exact hsum
    · intro y hy hne
      have hz : M y x=0 := by by_contra h; exact hne (support_translation M v hs h)
      simp [hz]
    · simp
  · intro y x
    split_ifs with h
    · rw [h]
    · by_contra hn
      apply h
      apply support_translation M v hs
      simpa using hn

 theorem weighted_translation_of_commute_or_anticommute {n : ℕ} (M : QMatrix n)
    (hu : M.conjTranspose*M=1)
    (hs : ∀ i, M*basisZ i=basisZ i*M ∨ M*basisZ i=-(basisZ i*M)) :
    ∃ v : Bits n, WeightedTranslation M v := by
  classical
  let v : Bits n := fun i => decide (M*basisZ i ≠ basisZ i*M)
  refine ⟨v,weighted_translation_of_signs M v hu ?_⟩
  intro i
  by_cases hc : M*basisZ i=basisZ i*M
  · simp [v,hc]
  · simpa [v,hc] using (hs i).resolve_left hc

 theorem weighted_translation_zero_diagonal {n : ℕ} (M : QMatrix n) (v : Bits n)
    (hw : WeightedTranslation M v) (hv : v ≠ fun _ => false) : ∀ x, M x x=0 := by
  obtain ⟨f,hf,he⟩ := hw
  intro x
  rw [he,ite_eq_right]
  intro hx
  apply hv
  funext i
  have h := congrFun hx i
  cases hvi : v i <;> cases hxi : x i <;> simp [translate,hvi,hxi] at h ⊢

 theorem weighted_translation_nonzero {n : ℕ} (M : QMatrix n) (v : Bits n)
    (hw : WeightedTranslation M v) (hz : ∀ x, M x x=0) : v ≠ fun _ => false := by
  intro hv
  obtain ⟨f,hf,he⟩ := hw
  let x : Bits n := fun _ => false
  have hx : translate v x=x := by
    funext i
    simp only [translate,hv,Bool.false_xor]
  have h := he x x
  rw [hz,hx,ite_eq_left rfl] at h
  have hn := hf x
  rw [← h,Complex.normSq_zero] at hn
  norm_num at hn


 theorem WeightedTranslation.support {n : ℕ} {M : QMatrix n} {v : Bits n}
    (hw : WeightedTranslation M v) {x y : Bits n} (h : M y x ≠ 0) :
    y=translate v x := by
  obtain ⟨f,hf,he⟩ := hw
  by_contra hn
  rw [he,ite_eq_right hn] at h
  exact h rfl

 theorem translate_pair_eq {n : ℕ} {v w x y : Bits n}
    (hx : x=translate v y) (hy : y=translate w x) : v=w := by
  funext i
  have hxi := congrFun hx i
  have hyi := congrFun hy i
  cases hv : v i <;> cases hw : w i <;> cases hxx : x i <;> cases hyy : y i <;>
    simp [translate,hv,hw,hxx,hyy] at hxi hyi ⊢

/-- Distinct XOR translations make every product diagonal entry vanish. -/
theorem distinct_translation_product_diagonal {n : ℕ} {R S : QMatrix n} {v w : Bits n}
    (hR : WeightedTranslation R v) (hS : WeightedTranslation S w) (hne : v ≠ w) :
    ∀ x, (R*S) x x=0 := by
  intro x
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y hy
  by_cases hr : R x y=0
  · simp [hr]
  by_cases hs : S y x=0
  · simp [hs]
  exact (hne (translate_pair_eq (hR.support hr) (hS.support hs))).elim

 theorem distinct_translation_trace_zero {n : ℕ} {R S : QMatrix n} {v w : Bits n}
    (hR : WeightedTranslation R v) (hS : WeightedTranslation S w) (hne : v ≠ w) :
    (R*S).trace=0 := by
  simp [Matrix.trace,Matrix.diag,distinct_translation_product_diagonal hR hS hne]

/-- A diagonal unitary is exactly translation zero. -/
theorem weighted_translation_of_diagonal {n : ℕ} (M : QMatrix n)
    (hd : Diagonal M) (hu : M.conjTranspose*M=1) :
    WeightedTranslation M (fun _ => false) := by
  refine ⟨fun x => M x x,?_,?_⟩
  · intro x
    have hs := unitary_column_mass M hu x
    rw [Finset.sum_eq_single x] at hs
    · exact hs
    · intro y hy hne
      simp [hd y x hne]
    · simp
  · intro y x
    have hx : translate (fun _ => false) x=x := by funext i; exact Bool.false_xor _
    rw [hx]
    split_ifs with he
    · rw [he]
    · exact hd y x he

end AmplitudeNorm.ComputationalReflection
