import AmplitudeNorm.ResourceNetworkSubstitution
import AmplitudeNorm.ResourceSimulationBounded

/-! Exact semantic bridges for the genuine whole-reference query compiler.
The accumulator's reassociation and all proof-only parsing choices disappear
from the final amplitude. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open RelationalOracle PhysicalCompilerWord CircuitTensor CircuitUnitarity

private theorem empty_fill {n : ℕ} (e : Fin 0 ↪ Fin n) (b : Bits n) : fillPorts e b Fin.elim0=b := by
  funext i
  apply fillPorts_off_port
  rintro ⟨j,_⟩
  exact Fin.elim0 j

/-- Raw assembly has exactly the amplitude of any well-typed physical witness
for its literal code list; the selected proof witness is observationally irrelevant. -/
theorem assembledInstance_amplitude {G : Library} (rs : ClosedCodes G)
    (P : Plan G 0 0) (hp : P.codes=rs.val) :
    (assembledInstance G rs).amplitude=P.matrix Fin.elim0 Fin.elim0 := by
  let T := P.compileFrom (identity G 0)
  let J : Instance G := ⟨T.width,T.circuit,T.initialBits,T.finalBits⟩
  have hr : instanceRaw (assembledInstance G rs)=instanceRaw J := by
    rw [← assemble_raw]
    unfold assemble
    rw [← hp,Plan.compileFrom_raw]
    rfl
  have he : assembledInstance G rs=J := by
    have h := congrArg (instanceParse G) hr
    simpa only [instanceParse_raw,Option.some.injEq] using h
  rw [he]
  have hm : J.amplitude=T.matrix Fin.elim0 Fin.elim0 := by
    simp only [Gadget.matrix,empty_fill]
    rfl
  rw [hm]
  change (P.compileFrom (identity G 0)).matrix Fin.elim0 Fin.elim0=_
  rw [Plan.compileFrom_matrix,identity_matrix,Matrix.mul_one]

def squareMatrix {G : Library} {w : ℕ} (blocks : List (Gadget G w w)) : QMatrix w :=
  blocks.foldr (fun T M => M*T.matrix) 1

private theorem tailPlan_matrix {G : Library} {w : ℕ} (y : Bits w) (blocks : List (Gadget G w w)) :
    (blocks.foldr Plan.cons (Plan.cons (LiveWireNetwork.postselect G y) (Plan.nil 0))).matrix =
      (LiveWireNetwork.postselect G y).matrix*squareMatrix blocks := by
  induction blocks with
  | nil => simp [Plan.matrix,squareMatrix]
  | cons T blocks ih =>
    simp only [List.foldr_cons,Plan.matrix,ih,squareMatrix]
    rw [Matrix.mul_assoc]

theorem closePlan_amplitude {G : Library} {w : ℕ} (x y : Bits w) (blocks : List (Gadget G w w)) :
    (closePlan x y blocks).matrix Fin.elim0 Fin.elim0=squareMatrix blocks y x := by
  classical
  rw [closePlan,Plan.matrix,tailPlan_matrix,Matrix.mul_apply]
  simp only [LiveWireNetwork.prepare_matrix,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply]
  simp [LiveWireNetwork.postselect_matrix]

/-- Literal output amplitude of the raw query compiler. -/
theorem GateFamily.query_amplitude {G H : Library} (R : GateFamily G H) (d : ℕ) (I : Instance H) :
    (R.query (d,I)).amplitude = squareMatrix (R.blocks d I) (doubleBits I.output) (doubleBits I.input) := by
  apply (assembledInstance_amplitude (R.closedQuery (d,I))
    (closePlan (doubleBits I.input) (doubleBits I.output) (R.blocks d I))
    (R.rawQuery_codes d I).symm).trans
  exact closePlan_amplitude _ _ _

/-- The canonical complement is exactly the collection of untouched wires. -/
theorem canonical_bypass_iff {m k : ℕ} (e : Fin m ↪ Fin (m+k)) (x y : Bits (m+k)) :
    SameOutside e y x ↔ y ∘ canonicalOrder e ∘ right m k = x ∘ canonicalOrder e ∘ right m k := by
  constructor
  · intro h
    funext j
    apply h
    rintro ⟨i,hi⟩
    have hs : canonicalOrder e (left m k i)=canonicalOrder e (right m k j) := by
      rw [canonicalOrder_selected]
      exact hi
    have he := (canonicalOrder e).injective hs
    exact Set.disjoint_left.mp (left_right_disjoint m k) ⟨i,rfl⟩ ⟨j,he.symm⟩
  · intro h i hi
    have hh : ∀t : Fin (m+k), canonicalOrder e t=i → y i=x i := by
      intro t
      refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) t
      · have he : e j=i := by
          change canonicalOrder e (left m k j)=i at hj
          rwa [canonicalOrder_selected] at hj
        exact (hi ⟨j,he⟩).elim
      · rw [← hj]
        exact congrFun h j
    exact hh ((canonicalOrder e).symm i) ((canonicalOrder e).apply_symm_apply i)

/-- Canonical physical placement has the ordinary unchanged-wire matrix lift. -/
theorem place_matrix_lift {G : Library} {m k : ℕ} (T : Gadget G m m) (e : Fin m ↪ Fin (m+k)) :
    (place T e e).matrix=liftMatrix e T.matrix := by
  classical
  ext y x
  rw [place_matrix]
  simp only [Matrix.one_apply,liftMatrix]
  by_cases h : SameOutside e y x
  · rw [ite_eq_left h,ite_eq_left ((canonical_bypass_iff e x y).mp h),mul_one]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h ((canonical_bypass_iff e x y).mpr hh)),mul_zero]

/-- Equal literal raw gadgets have equal matrices at every open boundary. -/
theorem matrix_eq_of_raw_eq {G : Library} {m n : ℕ} (T U : Gadget G m n)
    (h : raw T=raw U) : T.matrix=U.matrix := by
  ext y x
  have hr := congrArg (finish x y) h
  rw [finish_raw,finish_raw] at hr
  have he := congrArg (instanceParse G) hr
  simp only [instanceParse_raw,Option.some.injEq] at he
  exact congrArg Instance.amplitude he

theorem placeOn_matrix_lift {G : Library} {m w : ℕ} (T : Gadget G m m) (e : Fin m ↪ Fin w) :
    (placeOn T e).matrix=liftMatrix e T.matrix := by
  have hm : m ≤ w := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  calc
    (placeOn T e).matrix=(place T e e).matrix := by
      apply matrix_eq_of_raw_eq
      rw [← placeOnRaw_raw,← placeRaw_raw]
      unfold placeOnRaw
      rw [spareCount_ports,Nat.add_sub_cancel_left]
    _ = _ := place_matrix_lift T e

end AmplitudeNorm.ResourceNetworkMachine
