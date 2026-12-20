import AmplitudeNorm.CoherentMeasurementRecoveryGenericInversion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial

/-- Weighted homogeneity commutes with injective renaming. -/
theorem weighted_rename {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (w : τ → ℕ) (P : MvPolynomial σ ℂ) (d : ℕ)
    (hP : IsWeightedHomogeneous (w ∘ f) P d) :
    IsWeightedHomogeneous w (rename f P) d := by
  classical
  intro a ha
  have hm := mem_support_iff.mpr ha
  rw [support_rename_of_injective hf] at hm
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
  have hw : Finsupp.weight w (Finsupp.mapDomain f b) = Finsupp.weight (w ∘ f) b := by
    unfold Finsupp.weight
    simp
  rw [hw]
  exact hP (mem_support_iff.mp hb)

/-- Each literal output effect contributes its homogeneous degree exactly once. -/
theorem productOutput_weighted {σ : Type*} (w : σ → ℕ) (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial σ ℂ))
    (E : Fin n → Bool → MvPolynomial σ ℂ) (a : ℕ) (d : Fin n → ℕ)
    (hA : ∀ i j, IsWeightedHomogeneous w (A i j) a)
    (hE : ∀ i b, IsWeightedHomogeneous w (E i b) (d i)) :
    ∀ i j, IsWeightedHomogeneous w (productOutputContraction n A E i j) (a + ∑ i, d i) := by
  induction n generalizing a with
  | zero => simpa [productOutputContraction] using hA
  | succ n ih =>
    have hc : ∀ i j, IsWeightedHomogeneous w (pinRows A (E 0) i j) (a+d 0) := by
      intro i j
      simpa only [pinRows, Nat.add_comm] using
        ((hE 0 false).mul (hA _ _)).add ((hE 0 true).mul (hA _ _))
    have h := ih (pinRows A (E 0)) (fun i => E i.succ) (a+d 0)
      (fun i => d i.succ) hc (fun i => hE i.succ)
    simpa only [productOutputContraction, Fin.sum_univ_succ, Nat.add_assoc] using h

/-- Weight exactly the two coordinates of one homogeneous pair. -/
def coordinatePairWeight {σ : Type*} (x y : σ) (z : σ) : ℕ :=
  by classical exact (if z=x then 1 else 0) + (if z=y then 1 else 0)

theorem coordinatePairWeight_inr {α β : Type*} (x y z : β) :
    coordinatePairWeight (Sum.inr x : α ⊕ β) (Sum.inr y) (Sum.inr z) = coordinatePairWeight x y z := by
  classical
  simp [coordinatePairWeight]

theorem coordinatePairWeight_sum {σ : Type*} [Fintype σ] (x y : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (coordinatePairWeight x y) a = a x + a y := by
  classical
  rw [Finsupp.weight_eq_sum]
  simp [coordinatePairWeight, mul_add, Finset.sum_add_distrib, mul_ite]

instance boundaryVariablesFintype : (n : ℕ) → Fintype (BoundaryVariables Bool n)
  | 0 => inferInstance
  | n+1 => by
      letI := boundaryVariablesFintype n
      exact inferInstanceAs (Fintype (Bool ⊕ BoundaryVariables Bool n))

theorem baseVariable_injective (n : ℕ) : Function.Injective (baseVariable (σ := Bool) n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact Sum.inr_injective.comp ih

/-- Output weights vanish on every untouched input variable. -/
theorem outputWeight_base (n : ℕ) (i : Fin n) (b : Bool) :
    coordinatePairWeight (boundaryVariable (σ := Bool) n i false)
      (boundaryVariable n i true) (baseVariable n b) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coordinatePairWeight, boundaryVariable, baseVariable, BoundaryVariables, Fin.cases_zero]
    · simpa [coordinatePairWeight, boundaryVariable, baseVariable, BoundaryVariables, Fin.cases_succ] using ih j

/-- Every output variable has weight one for its own pair, zero for the rest. -/
theorem outputWeight_boundary (n : ℕ) (i j : Fin n) (b : Bool) :
    coordinatePairWeight (boundaryVariable (σ := Bool) n i false)
      (boundaryVariable n i true) (boundaryVariable n j b) = if j=i then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · cases b <;> simp [coordinatePairWeight, boundaryVariable, BoundaryVariables, Fin.cases_zero]
      · simp [coordinatePairWeight, boundaryVariable, BoundaryVariables, Fin.cases_zero, Fin.cases_succ, Sum.inr.injEq]
    · refine Fin.cases ?_ (fun j => ?_) j
      · have hz : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        simp [coordinatePairWeight, boundaryVariable, BoundaryVariables, Fin.cases_zero, Fin.cases_succ, hz]
      · change coordinatePairWeight (Sum.inr (boundaryVariable n i false) : Bool ⊕ BoundaryVariables Bool n)
          (Sum.inr (boundaryVariable n i true)) (Sum.inr (boundaryVariable n j b)) = _
        rw [coordinatePairWeight_inr]
        simpa only [Fin.succ_inj] using ih i j

theorem freeWeight_base (n : ℕ) (b : Bool) :
    coordinatePairWeight (baseVariable (σ := Bool) n false)
      (baseVariable n true) (baseVariable n b) = 1 := by
  simp only [coordinatePairWeight, (baseVariable_injective n).eq_iff]
  cases b <;> decide

theorem freeWeight_boundary (n : ℕ) (i : Fin n) (b : Bool) :
    coordinatePairWeight (baseVariable (σ := Bool) n false)
      (baseVariable n true) (boundaryVariable n i b) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coordinatePairWeight, boundaryVariable, baseVariable, BoundaryVariables, Fin.cases_zero]
    · simpa [coordinatePairWeight, boundaryVariable, baseVariable, BoundaryVariables, Fin.cases_succ] using ih j

/-- Any polynomial is homogeneous of degree zero for the zero weight. -/
theorem homogeneous_zero_weight (P : MvPolynomial Bool ℂ) :
    IsWeightedHomogeneous (fun _ : Bool => (0 : ℕ)) P 0 := by
  intro a ha
  rw [Finsupp.weight_eq_sum]
  simp

/-- The actual final contraction determinant has degree two in EVERY output
pair, derived from literal contractions rather than assumed as support data. -/
theorem formalOutput_det_output_homogeneous (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ)) :
    BoundaryHomogeneous n (formalOutput n A).det (fun _ => 2) := by
  intro a ha i
  let w := coordinatePairWeight (boundaryVariable (σ := Bool) n i false) (boundaryVariable n i true)
  have hb : ∀ r c, IsWeightedHomogeneous w ((A.map (baseLift n)) r c) 0 := by
    intro r c
    apply weighted_rename (baseVariable n) (baseVariable_injective n) w (A r c) 0
    convert homogeneous_zero_weight (A r c) using 1
    funext b
    exact outputWeight_base n i b
  have he : ∀ j b, IsWeightedHomogeneous w
      (X (boundaryVariable (σ := Bool) n j b) : MvPolynomial (BoundaryVariables Bool n) ℂ)
      (if j=i then 1 else 0) := by
    intro j b
    simpa only [w, outputWeight_boundary] using
      isWeightedHomogeneous_X ℂ w (boundaryVariable (σ := Bool) n j b)
  have hm := productOutput_weighted w n (A.map (baseLift n)) _ 0
    (fun j => if j=i then 1 else 0) hb he
  have hm' : ∀ r c, IsWeightedHomogeneous w (formalOutput n A r c) 1 := by
    simpa [formalOutput] using hm
  have hd : IsWeightedHomogeneous w (formalOutput n A).det 2 := by
    rw [← Matrix.det_submatrix_equiv_self CompactUnary.unaryFin, Matrix.det_fin_two]
    exact ((hm' _ _).mul (hm' _ _)).sub ((hm' _ _).mul (hm' _ _))
  simpa only [w, coordinatePairWeight_sum] using hd (mem_support_iff.mp ha)

/-- The free-input degree is doubled by the actual unary determinant. -/
theorem formalOutput_det_free_homogeneous (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ)) (D : ℕ)
    (hA : ∀ i j, FreeHomogeneous (A i j) D) :
    ∀ a ∈ (formalOutput n A).det.support,
      a (baseVariable n false) + a (baseVariable n true) = D+D := by
  let w := coordinatePairWeight (baseVariable (σ := Bool) n false) (baseVariable n true)
  have hb : ∀ r c, IsWeightedHomogeneous w ((A.map (baseLift n)) r c) D := by
    intro r c
    apply weighted_rename (baseVariable n) (baseVariable_injective n) w (A r c) D
    have hw : w ∘ baseVariable n = fun _ : Bool => 1 := funext (freeWeight_base n)
    rw [hw]
    exact hA r c
  have he : ∀ j b, IsWeightedHomogeneous w
      (X (boundaryVariable (σ := Bool) n j b) : MvPolynomial (BoundaryVariables Bool n) ℂ) 0 := by
    intro j b
    simpa only [w, freeWeight_boundary] using
      isWeightedHomogeneous_X ℂ w (boundaryVariable (σ := Bool) n j b)
  have hm := productOutput_weighted w n (A.map (baseLift n)) _ D (fun _ => 0) hb he
  have hm' : ∀ r c, IsWeightedHomogeneous w (formalOutput n A r c) D := by
    simpa [formalOutput] using hm
  have hd : IsWeightedHomogeneous w (formalOutput n A).det (D+D) := by
    rw [← Matrix.det_submatrix_equiv_self CompactUnary.unaryFin, Matrix.det_fin_two]
    exact ((hm' _ _).mul (hm' _ _)).sub ((hm' _ _).mul (hm' _ _))
  intro a ha
  simpa only [w, coordinatePairWeight_sum] using hd (mem_support_iff.mp ha)

/-- Support-degree arithmetic for the original witness times determinant. -/
theorem pair_degree_mul {σ : Type*} [Fintype σ] (x y : σ)
    (P Q : MvPolynomial σ ℂ) (d e : ℕ)
    (hP : ∀ a ∈ P.support, a x + a y = d)
    (hQ : ∀ a ∈ Q.support, a x + a y = e) :
    ∀ a ∈ (P*Q).support, a x + a y = d+e := by
  have hp : IsWeightedHomogeneous (coordinatePairWeight x y) P d := by
    intro a ha
    rw [coordinatePairWeight_sum]
    exact hP a (mem_support_iff.mpr ha)
  have hq : IsWeightedHomogeneous (coordinatePairWeight x y) Q e := by
    intro a ha
    rw [coordinatePairWeight_sum]
    exact hQ a (mem_support_iff.mpr ha)
  intro a ha
  simpa only [coordinatePairWeight_sum] using hp.mul hq (mem_support_iff.mp ha)

theorem total_witness_output_homogeneous (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ))
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ)
    (hP : BoundaryHomogeneous n P d) :
    BoundaryHomogeneous n (P * (formalOutput n A).det) (fun i => d i + 2) := by
  intro a ha i
  exact pair_degree_mul _ _ P _ (d i) 2 (fun a ha => hP a ha i)
    (fun a ha => formalOutput_det_output_homogeneous n A a ha i) a ha

theorem total_witness_free_homogeneous (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ)) (D : ℕ)
    (hA : ∀ i j, FreeHomogeneous (A i j) D)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (e : ℕ)
    (hP : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = e) :
    ∀ a ∈ (P * (formalOutput n A).det).support,
      a (baseVariable n false) + a (baseVariable n true) = e+(D+D) :=
  pair_degree_mul _ _ P _ e (D+D) hP (formalOutput_det_free_homogeneous n A D hA)

end AmplitudeNorm.CoherentMeasurementRecovery
