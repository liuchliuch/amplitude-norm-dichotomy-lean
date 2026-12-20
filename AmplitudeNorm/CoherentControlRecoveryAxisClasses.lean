import AmplitudeNorm.CoherentControlRecoveryAxisFamilies
import AmplitudeNorm.OrderedProjectionRecoveryCommutant
import AmplitudeNorm.OrderedProjectionRecoveryOrthogonality

/-! Finite unoriented axis classes and their actual range-support projections.
The basic data are precisely the previously derived conditional action fields. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl OrderedProjectionRecovery
open scoped ComplexOrder
variable {α I : Type*} [Fintype α] [DecidableEq α]

structure ConditionalFamily (I α : Type*) [Fintype α] [DecidableEq α] where
  frame : I → Matrix Bool Bool ℂ
  common : I → Matrix α α ℂ
  projection : I → Matrix α α ℂ
  unitary : ∀ i, frame i*(frame i).conjTranspose=1
  common_hermitian : ∀ i, (common i).IsHermitian
  projection_hermitian : ∀ i, (projection i).IsHermitian
  common_square : ∀ i, common i*common i=1-projection i
  projection_square : ∀ i, projection i*projection i=projection i
  common_projection : ∀ i, common i*projection i=0
  projection_common : ∀ i, projection i*common i=0
  commute : ∀ i j,
    conditionalOperator (axisOfFrame (frame i)) (common i) (projection i)*
      conditionalOperator (axisOfFrame (frame j)) (common j) (projection j)=
    conditionalOperator (axisOfFrame (frame j)) (common j) (projection j)*
      conditionalOperator (axisOfFrame (frame i)) (common i) (projection i)

namespace ConditionalFamily
variable (F : ConditionalFamily I α)

abbrev axis (i : I) := axisOfFrame (F.frame i)
abbrev operator (i : I) := conditionalOperator (F.axis i) (F.common i) (F.projection i)

def axisSetoid : Setoid I where
  r i j := F.axis i=F.axis j ∨ F.axis i= -F.axis j
  iseqv := ⟨fun i => Or.inl rfl, by
    intro i j h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,neg_neg]), by
    intro i j k hij hjk
    rcases hij with hij | hij <;> rcases hjk with hjk | hjk
    · exact Or.inl (hij.trans hjk)
    · exact Or.inr (hij.trans hjk)
    · exact Or.inr (by rw [hij,hjk])
    · exact Or.inl (by rw [hij,hjk,neg_neg])⟩

abbrev AxisClass := Quotient F.axisSetoid
abbrev Fiber (q : F.AxisClass) := {i : I // Quotient.mk F.axisSetoid i=q}

noncomputable instance : DecidableEq F.AxisClass := Classical.decEq _

noncomputable instance [Fintype I] : Fintype F.AxisClass := Fintype.ofFinite _
noncomputable instance [Fintype I] (q : F.AxisClass) : Fintype (F.Fiber q) := Fintype.ofFinite _

def representative (q : F.AxisClass) : I := q.out

theorem fiber_axis_relation (q : F.AxisClass) (i : F.Fiber q) :
    F.axis i=F.axis (F.representative q) ∨ F.axis i= -F.axis (F.representative q) := by
  exact Quotient.exact (s := F.axisSetoid) (i.property.trans (Quotient.out_eq q).symm)

def sign (q : F.AxisClass) (i : F.Fiber q) : ℂ :=
  if F.axis i=F.axis (F.representative q) then 1 else -1

theorem sign_square (q : F.AxisClass) (i : F.Fiber q) : F.sign q i*F.sign q i=1 := by
  unfold sign
  split <;> norm_num

theorem sign_selfAdjoint (q : F.AxisClass) (i : F.Fiber q) : IsSelfAdjoint (F.sign q i) := by
  unfold sign
  split <;> simp [IsSelfAdjoint]

theorem axis_signed (q : F.AxisClass) (i : F.Fiber q) :
    F.axis i=F.sign q i • F.axis (F.representative q) := by
  unfold sign
  split_ifs with h
  · simpa only [one_smul] using h
  · simpa only [neg_smul,one_smul] using (F.fiber_axis_relation q i).resolve_left h

def orientedCommon (q : F.AxisClass) (i : F.Fiber q) : Matrix α α ℂ := F.sign q i • F.common i

theorem oriented_operator (q : F.AxisClass) (i : F.Fiber q) :
    conditionalOperator (F.axis (F.representative q)) (F.orientedCommon q i) (F.projection i) =
      F.sign q i • F.operator i := by
  dsimp only [operator,orientedCommon]
  rw [F.axis_signed q i]
  simp only [conditionalOperator,Matrix.kronecker,Matrix.smul_kronecker,Matrix.kronecker_smul,
    smul_add,smul_smul,F.sign_square,one_smul]

/-- Orientation of a class changes only mathematical scalar signs, and the
actual separately commuting projection families are derived. -/
theorem class_orderedFamilies (q : F.AxisClass) :
    OrderedFamilies
      (fun i : F.Fiber q => (axisUpper (F.orientedCommon q i) (F.projection i)).toEuclideanLin)
      (fun i : F.Fiber q => (axisLower (F.orientedCommon q i) (F.projection i)).toEuclideanLin) := by
  apply same_axis_orderedFamilies (F.frame (F.representative q)) (F.unitary _)
  · intro i
    exact (F.common_hermitian i).smul (F.sign_selfAdjoint q i)
  · exact fun i => F.projection_hermitian i
  · intro i
    simp only [orientedCommon,Matrix.smul_mul,Matrix.mul_smul,smul_smul,F.sign_square,one_smul,F.common_square]
  · exact fun i => F.projection_square i
  · intro i
    simp only [orientedCommon,Matrix.smul_mul,F.common_projection,smul_zero]
  · intro i
    simp only [orientedCommon,Matrix.mul_smul,F.projection_common,smul_zero]
  · intro i j
    rw [F.oriented_operator q i,F.oriented_operator q j]
    simp only [Matrix.smul_mul,Matrix.mul_smul,F.commute]
    exact smul_comm _ _ _

variable [Fintype I]

def classSupport (q : F.AxisClass) : Matrix α α ℂ :=
  projectionMatrix (LinearMap.range (∑ i : F.Fiber q, F.projection i).toEuclideanLin)

theorem classSupport_eq_axisSupport (q : F.AxisClass) :
    F.classSupport q=axisSupport (F.orientedCommon q) (fun i : F.Fiber q => F.projection i) := by
  symm
  unfold axisSupport classSupport
  rw [supportProjectionMatrix_eq_sum_range (F.class_orderedFamilies q)]
  simp only [axis_difference]

theorem classSupport_member (q : F.AxisClass) (i : F.Fiber q) :
    F.classSupport q*F.common i=F.common i*F.classSupport q ∧
    F.classSupport q*F.projection i=F.projection i ∧
    F.projection i*F.classSupport q=F.projection i := by
  have h := axisSupport_properties (F.orientedCommon q) (fun i : F.Fiber q => F.projection i)
    (F.class_orderedFamilies q) i
  rw [← F.classSupport_eq_axisSupport q] at h
  refine ⟨?_,h.2⟩
  have he := congrArg (fun M : Matrix α α ℂ => F.sign q i • M) h.1
  simpa only [orientedCommon,Matrix.mul_smul,Matrix.smul_mul,smul_smul,F.sign_square,one_smul] using he

theorem different_classes_noncommute (q r : F.AxisClass) (hqr : q ≠ r)
    (i : F.Fiber q) (j : F.Fiber r) : F.axis i*F.axis j ≠ F.axis j*F.axis i := by
  intro hc
  have hrel := commuting_axis_eq_or_neg (F.frame i) (F.axis j) (F.unitary i)
    (axisOfFrame_square (F.frame j) (F.unitary j))
    (axisOfFrame_trace (F.frame j) (F.unitary j)) hc
  have he : Quotient.mk F.axisSetoid j.val=Quotient.mk F.axisSetoid i.val :=
    Quotient.sound (show F.axisSetoid.r j.val i.val from hrel)
  exact hqr (i.property.symm.trans (he.symm.trans j.property))

theorem different_classes_cross (q r : F.AxisClass) (hqr : q ≠ r)
    (i : F.Fiber q) (j : F.Fiber r) :
    F.projection i*F.projection j=0 ∧ F.projection j*F.projection i=0 ∧
    F.common i*F.common j=F.common j*F.common i ∧
    F.projection i*F.common j=F.common j*F.projection i ∧
    F.common i*F.projection j=F.projection j*F.common i :=
  noncommuting_axes_cross_commutations _ _ _ _ _ _
    (F.projection_hermitian i) (F.projection_hermitian j)
    (F.projection_square i) (F.projection_square j)
    (F.different_classes_noncommute q r hqr i j) (F.commute i j)

theorem classSupport_orthogonal (q r : F.AxisClass) (hqr : q ≠ r) :
    F.classSupport q*F.classSupport r=0 ∧ F.classSupport r*F.classSupport q=0 := by
  apply sum_range_projections_mul_eq_zero
  · exact fun i => F.projection_hermitian i
  · exact fun i j => (F.different_classes_cross q r hqr i j).1

theorem classSupport_hermitian (q : F.AxisClass) : (F.classSupport q).IsHermitian :=
  projectionMatrix_hermitian _

theorem classSupport_square (q : F.AxisClass) : F.classSupport q*F.classSupport q=F.classSupport q :=
  projectionMatrix_square _

/-- Every class support reduces every conditional common/projection operator,
including operators from other classes. -/
theorem classSupport_commute_all (q : F.AxisClass) (j : I) :
    F.classSupport q*F.common j=F.common j*F.classSupport q ∧
    F.classSupport q*F.projection j=F.projection j*F.classSupport q := by
  let r : F.AxisClass := Quotient.mk F.axisSetoid j
  let jj : F.Fiber r := ⟨j,rfl⟩
  by_cases hqr : q=r
  · subst q
    have h := F.classSupport_member r jj
    exact ⟨h.1,h.2.1.trans h.2.2.symm⟩
  · constructor
    · apply sum_range_projection_commute
      · exact F.common_hermitian j
      · intro i
        exact (F.different_classes_cross q r hqr i jj).2.2.2.1.symm
    · apply sum_range_projection_commute
      · exact F.projection_hermitian j
      · intro i
        have h := F.different_classes_cross q r hqr i jj
        exact h.2.1.trans h.1.symm

/-- A member projection lives in exactly its own class support. -/
theorem classSupport_mul_projection (q : F.AxisClass) (j : I) :
    F.classSupport q*F.projection j =
      if q=Quotient.mk F.axisSetoid j then F.projection j else 0 := by
  classical
  let r : F.AxisClass := Quotient.mk F.axisSetoid j
  let jj : F.Fiber r := ⟨j,rfl⟩
  by_cases hqr : q=r
  · simp only [← show r=Quotient.mk F.axisSetoid j from rfl, hqr,↓reduceIte]
    exact (F.classSupport_member r jj).2.1
  · have hpr := (F.classSupport_member r jj).2.1
    have hpq := (F.classSupport_orthogonal q r hqr).1
    simp only [← show r=Quotient.mk F.axisSetoid j from rfl, hqr,↓reduceIte]
    calc
      _ = F.classSupport q*(F.classSupport r*F.projection j) := by rw [hpr]
      _ = 0 := by rw [← Matrix.mul_assoc,hpq,Matrix.zero_mul]

end ConditionalFamily
end AmplitudeNorm.CoherentControlRecovery
