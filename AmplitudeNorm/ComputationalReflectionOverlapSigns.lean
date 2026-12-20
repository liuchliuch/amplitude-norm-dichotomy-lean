import AmplitudeNorm.ComputationalReflectionOverlapPorts

/-! Actual one-site overlap dichotomies and their exact nonzero coefficients. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement
open scoped BigOperators

 theorem parity_all_false (n : ℕ) : parity (fun _ : Fin n => false)=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,Bool.false_xor]
    convert ih using 1
    apply congrArg (fun x : Bits n => parity x)
    funext i
    rfl

 theorem exists_tail_true {n : ℕ} (v : Bits (n+1)) (hp : parity v=false) (h0 : v 0=true) :
    ∃ j : Fin n, v j.succ=true := by
  by_contra h
  push Not at h
  have ht : Fin.tail v=(fun _ => false) := by
    ext j
    exact Bool.eq_false_of_not_eq_true (h j)
  have hh : parity v=true := by simp [parity,h0,ht,parity_all_false]
  rw [hp] at hh
  exact Bool.noConfusion hh

 theorem overlap_extensions_ne {m n : ℕ} (v : Bits (m+1)) (w : Bits (n+1))
    (hp : parity v=false) (h0 : v 0=true) :
    extendBits (overlapLeft m n) v ≠ extendBits (overlapRight m n) w := by
  obtain ⟨j,hj⟩ := exists_tail_true v hp h0
  intro he
  have h := congrFun he (overlapLeft m n j.succ)
  rw [extend_on,extend_off _ _ _ (overlapLeft_succ_outside_right j),hj] at h
  exact Bool.noConfusion h

 theorem circuit_dichotomy_any {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U V : Circuit (DaggerLibrary.library G) n) (i j : Fin n) {v w : Bits n}
    (hv : WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v)
    (hw : WeightedTranslation (V.eval*basisZ j*V.eval.conjTranspose) w) (hne : v ≠ w) :
    let R := U.eval*basisZ i*U.eval.conjTranspose
    let S := V.eval*basisZ j*V.eval.conjTranspose
    R*S=S*R ∨ R*S=-(S*R) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he : n+1=1+n := Nat.add_comm n 1
    revert U V i j v w
    rw [he]
    intro U V i j v w hv hw hne
    exact circuit_distinct_reflection_dichotomy hcoh hf hn U V i j hv hw hne

 theorem weighted_product_coefficient {n : ℕ} (R S : QMatrix n) (v w : Bits n)
    (f g : Bits n → ℂ)
    (hR : ∀ y x, R y x=if y=translate v x then f x else 0)
    (hS : ∀ y x, S y x=if y=translate w x then g x else 0) (x : Bits n) :
    (R*S) (translate v (translate w x)) x=f (translate w x)*g x := by
  rw [mul_weighted_translation R S w g hS,hR,ite_eq_left rfl]

 theorem translations_commute {n : ℕ} (v w x : Bits n) :
    translate v (translate w x)=translate w (translate v x) := by
  ext i
  cases hv : v i <;> cases hw : w i <;> cases hx : x i <;> simp [translate,hv,hw,hx]

 theorem overlap_coefficient_relation {m n : ℕ} (R : QMatrix (m+1)) (S : QMatrix (n+1))
    (v : Bits (m+1)) (w : Bits (n+1)) (f : Bits (m+1) → ℂ) (g : Bits (n+1) → ℂ)
    (hR : ∀ y x, R y x=if y=translate v x then f x else 0)
    (hS : ∀ y x, S y x=if y=translate w x then g x else 0)
    (a : ℂ) (ha : liftMatrix (overlapLeft m n) R*liftMatrix (overlapRight m n) S=
      a • (liftMatrix (overlapRight m n) S*liftMatrix (overlapLeft m n) R))
    (b : Bool) (x : Bits m) (y : Bits n) :
    f (Fin.cons (Bool.xor (w 0) b) x)*g (Fin.cons b y)=
      a*(g (Fin.cons (Bool.xor (v 0) b) y)*f (Fin.cons b x)) := by
  let z : Bits ((m+n)+1) := Fin.cons b (join x y)
  let vl := extendBits (overlapLeft m n) v
  let wr := extendBits (overlapRight m n) w
  have h := congrArg (fun M : QMatrix ((m+n)+1) => M (translate vl (translate wr z)) z) ha
  simp only [Matrix.smul_apply,smul_eq_mul] at h
  rw [weighted_product_coefficient _ _ vl wr _ _
    (lift_translation_coefficients _ R v f hR) (lift_translation_coefficients _ S w g hS)] at h
  rw [translations_commute vl wr z,weighted_product_coefficient _ _ wr vl _ _
    (lift_translation_coefficients _ S w g hS) (lift_translation_coefficients _ R v f hR)] at h
  simpa only [z,vl,wr,overlapLeft_after_right,overlapRight_after_left,
    overlap_left_coordinates,overlap_right_coordinates] using h

end AmplitudeNorm.ComputationalReflection
