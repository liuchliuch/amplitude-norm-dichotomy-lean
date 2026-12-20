import AmplitudeNorm.CoherentMeasurementRecoveryRecursiveWitness
import AmplitudeNorm.CoherentMeasurementRecoveryExtraction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_pinRows (φ : R →+* S) {n : ℕ} {ι : Type*}
    (A : Matrix (Bits (n+1)) ι R) (e : Bool → R) :
    (pinRows A e).map φ = pinRows (A.map φ) (fun b => φ (e b)) := by
  ext y x
  simp [pinRows]

theorem map_productOutputContraction (φ : R →+* S) {ι : Type*} (n : ℕ)
    (A : Matrix (Bits (n+1)) ι R) (E : Fin n → Bool → R) :
    (productOutputContraction n A E).map φ =
      productOutputContraction n (A.map φ) (fun i b => φ (E i b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [productOutputContraction, ih, map_pinRows]

variable {σ : Type*}

/-- Embed the untouched variables behind all still-symbolic boundary pairs. -/
def baseVariable : (n : ℕ) → σ → BoundaryVariables σ n
  | 0, x => x
  | n+1, x => Sum.inr (baseVariable n x)

def baseLift (n : ℕ) : MvPolynomial σ ℂ →+* MvPolynomial (BoundaryVariables σ n) ℂ :=
  (rename (baseVariable n)).toRingHom

@[simp] theorem specializePairHom_X_left (v : ℂ × ℂ) (b : Bool) :
    specializePairHom (σ := σ) v (X (Sum.inl b)) = C (if b then v.2 else v.1) := by
  simp [specializePairHom, sumAlgEquiv_X_inl]

@[simp] theorem specializePairHom_X_right (v : ℂ × ℂ) (x : σ) :
    specializePairHom v (X (Sum.inr x)) = X x := by
  simp [specializePairHom, sumAlgEquiv_X_inr]

@[simp] theorem specializePairHom_C (v : ℂ × ℂ) (c : ℂ) :
    specializePairHom (σ := σ) v (C c) = C c := by
  simp [specializePairHom, sumAlgEquiv_C_inl]

/-- Pair substitution leaves every original free/input variable untouched. -/
theorem specializePairHom_baseLift (n : ℕ) (v : ℂ × ℂ) (P : MvPolynomial σ ℂ) :
    specializePairHom v (baseLift (n+1) P) = baseLift n P := by
  have he : (specializePairHom v).comp (baseLift (σ := σ) (n+1)) = baseLift n := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [baseLift]
    · intro x
      simp [baseLift, baseVariable]
  exact DFunLike.congr_fun he P

/-- Literal symbolic unary contraction over all remaining output variables. -/
def formalOutput (n : ℕ) (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial σ ℂ)) :
    Matrix (Bits 1) (Bits 1) (MvPolynomial (BoundaryVariables σ n) ℂ) :=
  productOutputContraction n (A.map (baseLift n))
    (fun i b => X (boundaryVariable (σ := σ) n i b))

/-- Symbolic substitution produces exactly the next literal measured matrix. -/
theorem specialize_formalOutput (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) (MvPolynomial σ ℂ)) (v : ℂ × ℂ) :
    (formalOutput (n+1) A).map (specializePairHom v) =
      formalOutput n (pinRows A (fun b => C (if b then v.2 else v.1))) := by
  unfold formalOutput
  rw [map_productOutputContraction]
  simp only [productOutputContraction]
  have hA : (A.map (baseLift (n+1))).map (specializePairHom v) = A.map (baseLift n) := by
    funext i j
    exact specializePairHom_baseLift n v (A i j)
  rw [hA]
  have he0 : (fun b => specializePairHom v (X (boundaryVariable (σ := σ) (n+1) 0 b))) =
      (fun b => baseLift (σ := σ) n (C (if b then v.2 else v.1))) := by
    funext b
    simp [boundaryVariable, BoundaryVariables, Fin.cases_zero, baseLift]
  have het : (fun (i : Fin n) b => specializePairHom v
      (X (boundaryVariable (σ := σ) (n+1) i.succ b))) = (fun i b => X (boundaryVariable (σ := σ) n i b)) := by
    funext i b
    simp [boundaryVariable, BoundaryVariables, Fin.cases_succ]
  rw [he0, het, ← map_pinRows]

/-- The final determinant updates by the same ring homomorphism as P. -/
theorem specialize_formalOutput_det (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) (MvPolynomial σ ℂ)) (v : ℂ × ℂ) :
    specializePair (formalOutput (n+1) A).det v =
      (formalOutput n (pinRows A (fun b => C (if b then v.2 else v.1)))).det := by
  change specializePairHom v (formalOutput (n+1) A).det = _
  rw [RingHom.map_det]
  change ((formalOutput (n+1) A).map (specializePairHom v)).det = _
  rw [specialize_formalOutput]

end AmplitudeNorm.CoherentMeasurementRecovery
