import AmplitudeNorm.PhysicalFlowClosure

namespace AmplitudeNorm.JointWeightProjection
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def localZ {n : ℕ} (j : Fin n) : QMatrix n :=
  Matrix.diagonal (fun x => if x j then (-1 : ℂ) else 1)

def Matches (s : Option Bool) (a b : Bool) : Prop :=
  match s with
  | none => a=b
  | some v => a=v ∧ b=(!v)

noncomputable def part {n : ℕ} (j : Fin n) (s : Option Bool) (X : QMatrix n) : QMatrix n :=
  by
    classical
    exact fun y x => if Matches s (y j) (x j) then X y x else 0

theorem localZ_lie_apply {n : ℕ} (j : Fin n) (X : QMatrix n) (y x : Bits n) :
    ⁅localZ j,X⁆ y x =
      ((if y j then (-1:ℂ) else 1)-(if x j then (-1:ℂ) else 1))*X y x := by
  change (localZ j * X-X*localZ j) y x = _
  simp only [localZ,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

/-- The zero eigenspace projection of ad Z, with real coefficients. -/
theorem part_none {n : ℕ} (j : Fin n) (X : QMatrix n) :
    part j none X = X - (1/4 : ℝ) • ⁅localZ j,⁅localZ j,X⁆⁆ := by
  ext y x
  simp only [part,Matches,Matrix.sub_apply,Matrix.smul_apply,localZ_lie_apply,Complex.real_smul]
  cases hy : y j <;> cases hx : x j <;> simp [hy,hx] <;> ring

/-- The signed ±2 eigenspace projections use ad Z and its square. -/
theorem part_some {n : ℕ} (j : Fin n) (v : Bool) (X : QMatrix n) :
    part j (some v) X = (1/8 : ℝ) • ⁅localZ j,⁅localZ j,X⁆⁆ +
      (if v then (-1/4 : ℝ) else 1/4) • ⁅localZ j,X⁆ := by
  ext y x
  simp only [part,Matches,Matrix.add_apply,Matrix.smul_apply,localZ_lie_apply,Complex.real_smul]
  cases v <;> cases hy : y j <;> cases hx : x j <;> simp [hy,hx] <;> ring

theorem part_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n)) (j : Fin n)
    (hZ : localZ j ∈ L) {X : QMatrix n} (hX : X ∈ L) (s : Option Bool) : part j s X ∈ L := by
  have h1 := L.lie_mem hZ hX
  have h2 := L.lie_mem hZ h1
  cases s with
  | none => rw [part_none]; exact L.sub_mem hX (L.smul_mem _ h2)
  | some v => rw [part_some]; exact L.add_mem (L.smul_mem _ h2) (L.smul_mem _ h1)

noncomputable def jointPart {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Option Bool)
    (X : QMatrix n) : QMatrix n :=
  by
    classical
    exact fun y x => if ∀ j ∈ S, Matches (p j) (y j) (x j) then X y x else 0

@[simp] theorem jointPart_empty {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n) :
    jointPart ∅ p X = X := by ext y x; simp [jointPart]

theorem jointPart_insert {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (p : Fin n → Option Bool) (X : QMatrix n) :
    jointPart (insert j S) p X = part j (p j) (jointPart S p X) := by
  classical
  ext y x
  simp only [jointPart,part,Finset.mem_insert,forall_eq_or_imp]
  by_cases hj : Matches (p j) (y j) (x j) <;>
    by_cases hs : ∀ k ∈ S, Matches (p k) (y k) (x k) <;> simp_all

/-- Every joint spectral component is obtained by iterated real Lie operations. -/
theorem jointPart_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hZ : ∀ j, localZ j ∈ L) {X : QMatrix n} (hX : X ∈ L)
    (S : Finset (Fin n)) (p : Fin n → Option Bool) : jointPart S p X ∈ L := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hX
  | @insert j S hj ih =>
    rw [jointPart_insert]
    exact part_mem L j (hZ j) ih (p j)

def entryPattern {n : ℕ} (y x : Bits n) (j : Fin n) : Option Bool :=
  if y j = x j then none else some (y j)

theorem entryPattern_matches {n : ℕ} (y x : Bits n) (j : Fin n) :
    Matches (entryPattern y x j) (y j) (x j) := by
  cases hy : y j <;> cases hx : x j <;> simp [entryPattern,Matches,hy,hx]

/-- Isolating the weight of a nonzero entry never loses that entry. -/
theorem jointPart_entry {n : ℕ} (X : QMatrix n) (y x : Bits n) :
    jointPart Finset.univ (entryPattern y x) X y x = X y x := by
  simp [jointPart,entryPattern_matches]

/-- Inactive coordinates are exactly diagonal in the isolated component. -/
theorem jointPart_inactive_zero {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n)
    (j : Fin n) (hp : p j = none) (y x : Bits n) (hj : y j ≠ x j) :
    jointPart Finset.univ p X y x = 0 := by
  unfold jointPart
  split_ifs with h
  · exact (hj (by simpa [Matches,hp] using h j (Finset.mem_univ j))).elim
  · rfl

/-- Active coordinates have one fixed oriented transition, not an arbitrary block. -/
theorem jointPart_active_zero {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n)
    (j : Fin n) (v : Bool) (hp : p j = some v) (y x : Bits n)
    (hj : ¬ (y j = v ∧ x j = !v)) : jointPart Finset.univ p X y x = 0 := by
  unfold jointPart
  split_ifs with h
  · exact (hj (by simpa [Matches,hp] using h j (Finset.mem_univ j))).elim
  · rfl

/-- Actual local positive-filter generators discharge the spectral-control premise. -/
theorem localZ_physical {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    {n : ℕ} (j : Fin (1+n)) : localZ j ∈ PhysicalFlowClosure.physicalLie G (1+n) := by
  have h := PhysicalFlowClosure.localZ_generator hG hf (PhysicalDiagonalFilters.wirePort j)
  rw [PhysicalFlowClosure.unaryZ,PhysicalFlowClosure.lift_diagonal] at h
  convert h using 1
  simp only [Function.comp_apply,PhysicalDiagonalFilters.wirePort_apply,localZ]
  rfl

/-- A genuine isolated nonzero component has at least two active wires. -/
theorem exists_physical_joint_component {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) :
    ∃ n, ∃ X : QMatrix (1+n), ∃ y x : Bits (1+n),
      X ∈ PhysicalFlowClosure.physicalLie G (1+n) ∧ X y x ≠ 0 ∧
      ∃ j k : Fin (1+n), j ≠ k ∧ y j ≠ x j ∧ y k ≠ x k ∧
        jointPart Finset.univ (entryPattern y x) X ∈ PhysicalFlowClosure.physicalLie G (1+n) ∧
        jointPart Finset.univ (entryPattern y x) X y x ≠ 0 := by
  obtain ⟨n,X,hX,y,x,hyx,hentry⟩ := PhysicalFlowClosure.exists_offdiagonal_generator hG hf
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ x j := by
    by_contra h
    push_neg at h
    exact hyx (funext h)
  obtain ⟨k,hkj,hk⟩ : ∃ k, k ≠ j ∧ y k ≠ x k := by
    by_contra h
    push_neg at h
    exact hentry (PhysicalFlowClosure.generator_single_flip_zero hG hX x y j hj h)
  refine ⟨n,X,y,x,hX,hentry,j,k,hkj.symm,hj,hk,?_,?_⟩
  · exact jointPart_mem _ (localZ_physical hG hf) hX _ _
  · rwa [jointPart_entry]

end AmplitudeNorm.JointWeightProjection
