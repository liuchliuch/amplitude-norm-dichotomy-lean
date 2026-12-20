import AmplitudeNorm.CompactUnaryAxisAction
import AmplitudeNorm.CompactAxisPencil

/-! If every actual invertible unary preserves the supporting Bloch axis,
one common mathematical unary frame makes every such gadget monomial. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open Matrix CompactGHZ

def axisBasisVector : Fin 2 → ℂ := ![1,0]

theorem axisBasisVector_ne_zero : axisBasisVector ≠ 0 := by
  intro hz
  have h := congrFun hz 0
  norm_num [axisBasisVector] at h

@[simp] theorem bloch_axisBasisVector : bloch (vectorRay axisBasisVector) = blochZ :=
  bloch_second_zero 1 one_ne_zero

theorem bloch_vector_smul (c : ℂ) (hc : c ≠ 0) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    bloch (vectorRay (c • v)) = bloch (vectorRay v) := by
  apply bloch_eq_of_same_ray _ _
    ((vectorRay_nonzero_iff _).mpr (smul_ne_zero hc hv)) ((vectorRay_nonzero_iff _).mpr hv)
  change (c*v 0)*v 1 = v 0*(c*v 1)
  ring

theorem unitary_preserves_bloch_poles (F : QubitMatrix) (hF : IsUnitary F)
    (a b : Fin 2 → ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : bloch (vectorRay b) = bloch (vectorRay a) ∨
      bloch (vectorRay b) = -bloch (vectorRay a)) :
    bloch (vectorRay (F.mulVec b)) = bloch (vectorRay (F.mulVec a)) ∨
      bloch (vectorRay (F.mulVec b)) = -bloch (vectorRay (F.mulVec a)) := by
  have hA := bloch_unit _ ((vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero F hF a ha))
  have hB := bloch_unit _ ((vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero F hF b hb))
  have haa := bloch_unit _ ((vectorRay_nonzero_iff _).mpr ha)
  have hd := unitary_bloch_dot F hF b a hb ha
  rcases h with he | he
  · left
    apply unitBloch_dot_one hB hA
    rw [hd,he]
    exact haa
  · right
    apply unitBloch_dot_neg_one hA hB
    rw [dotProduct_comm,hd,he,neg_dotProduct,
      show bloch (vectorRay a) ⬝ᵥ bloch (vectorRay a) = 1 from haa]

theorem bloch_poles_coordinates (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (h : bloch (vectorRay v) = blochZ ∨ bloch (vectorRay v) = -blochZ) :
    v 1 = 0 ∨ v 0 = 0 := by
  have hv' := (vectorRay_nonzero_iff v).mpr hv
  rcases h with he | he
  · left
    by_contra hn
    have hd : ProjectiveGrid.DistinctRays (vectorRay v) (1,0) := by
      simpa [ProjectiveGrid.DistinctRays,vectorRay] using Ne.symm hn
    exact (distinctRays_bloch_ne _ _ hv' (Or.inl one_ne_zero) hd)
      (he.trans (bloch_second_zero 1 one_ne_zero).symm)
  · right
    by_contra hn
    have hd : ProjectiveGrid.DistinctRays (vectorRay v) (0,1) := by
      simpa [ProjectiveGrid.DistinctRays,vectorRay] using hn
    exact (distinctRays_bloch_ne _ _ hv' (Or.inr one_ne_zero) hd)
      (he.trans (bloch_first_zero 1 one_ne_zero).symm)

/-- A unitary fixing the unoriented Z axis is diagonal or antidiagonal. -/
theorem unitary_monomial_of_axis_poles (M : QubitMatrix) (hM : IsUnitary M)
    (hp : bloch (vectorRay (M.mulVec axisBasisVector)) = blochZ ∨
      bloch (vectorRay (M.mulVec axisBasisVector)) = -blochZ) :
    CompactAxis.Diagonal M ∨ CompactAxis.Antidiagonal M := by
  have hv := unitary_mulVec_nonzero M hM axisBasisVector axisBasisVector_ne_zero
  have hc := bloch_poles_coordinates _ hv hp
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,axisBasisVector,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_zero,add_zero] at hc
  have hn := congrArg (fun A : QubitMatrix => A 0 0) hM.1
  have ho := congrArg (fun A : QubitMatrix => A 0 1) hM.1
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Matrix.one_apply,ite_true,ite_false,show (0 : Fin 2) ≠ 1 from by decide] at hn ho
  rcases hc with h10 | h00
  · have h00 : M 0 0 ≠ 0 := by intro hz; simp [hz,h10] at hn
    left
    refine ⟨?_,h10⟩
    have hh : star (M 0 0) * M 0 1 = 0 := by simpa only [h10,star_zero,zero_mul,add_zero] using ho
    exact (mul_eq_zero.mp hh).resolve_left (star_ne_zero.mpr h00)
  · have h10 : M 1 0 ≠ 0 := by intro hz; simp [hz,h00] at hn
    right
    refine ⟨h00,?_⟩
    have hh : star (M 1 0) * M 1 1 = 0 := by simpa only [h00,star_zero,zero_mul,zero_add] using ho
    exact (mul_eq_zero.mp hh).resolve_left (star_ne_zero.mpr h10)

/-- Conjugating an axis-preserving unitary into an axis frame makes it monomial. -/
theorem conjugate_axis_preserving_monomial (a : Fin 2 → ℂ) (ha : a ≠ 0)
    (F : QubitMatrix) (hF : IsUnitary F) (d : ℂ) (hd : d ≠ 0)
    (hFa : F.mulVec a = d • axisBasisVector)
    (N : QubitMatrix) (hN : IsUnitary N)
    (haxis : bloch (vectorRay (N.mulVec a)) = bloch (vectorRay a) ∨
      bloch (vectorRay (N.mulVec a)) = -bloch (vectorRay a)) :
    CompactAxis.Diagonal (F*N*F.conjTranspose) ∨ CompactAxis.Antidiagonal (F*N*F.conjTranspose) := by
  let M := F*N*F.conjTranspose
  have hFd : IsUnitary F.conjTranspose := by
    simpa only [IsUnitary,Matrix.conjTranspose_conjTranspose] using And.symm hF
  have hM : IsUnitary M := unitary_mul (unitary_mul hF hN) hFd
  apply unitary_monomial_of_axis_poles M hM
  have hp := unitary_preserves_bloch_poles F hF a (N.mulVec a) ha
    (unitary_mulVec_nonzero N hN a ha) haxis
  have hbFa : bloch (vectorRay (F.mulVec a)) = blochZ := by
    rw [hFa,bloch_vector_smul d hd axisBasisVector axisBasisVector_ne_zero,bloch_axisBasisVector]
  have hmul : F.mulVec (N.mulVec a) = d • M.mulVec axisBasisVector := by
    have hcancel : F.conjTranspose.mulVec (F.mulVec a) = a := by
      rw [Matrix.mulVec_mulVec,hF.1,Matrix.one_mulVec]
    calc
      _ = M.mulVec (F.mulVec a) := by
        dsimp only [M]
        simp only [← Matrix.mulVec_mulVec,hcancel]
      _ = _ := by rw [hFa,Matrix.mulVec_smul]
  rw [hbFa,hmul,bloch_vector_smul d hd _ (unitary_mulVec_nonzero M hM _ axisBasisVector_ne_zero)] at hp
  exact hp

/-- A nonzero overall scalar cannot change the zero pattern. -/
theorem monomial_of_smul (c : ℂ) (hc : c ≠ 0) (M : QubitMatrix)
    (h : CompactAxis.Diagonal (c • M) ∨ CompactAxis.Antidiagonal (c • M)) :
    CompactAxis.Diagonal M ∨ CompactAxis.Antidiagonal M := by
  simpa [CompactAxis.Diagonal,CompactAxis.Antidiagonal,Matrix.smul_apply,smul_eq_mul,hc] using h

/-- The exact fixed-axis interface: a common mathematical unitary frame
makes every invertible actual Γ unary diagonal or antidiagonal. -/
theorem exists_common_monomial_frame {G : Library} (hG : ¬ G.HasUnaryFilter)
    (a : Fin 2 → ℂ) (ha : a ≠ 0)
    (hfix : ∀ T : Gadget (DaggerLibrary.library G) 1 1, T.matrix.det ≠ 0 →
      ∀ N : QubitMatrix, IsUnitary N → ∀ t : ℂ, t ≠ 0 → N = t • finUnary T.matrix →
        bloch (vectorRay (N.mulVec a)) = bloch (vectorRay a) ∨
        bloch (vectorRay (N.mulVec a)) = -bloch (vectorRay a)) :
    ∃ F : QubitMatrix, IsUnitary F ∧
      ∀ T : Gadget (DaggerLibrary.library G) 1 1, T.matrix.det ≠ 0 →
        CompactAxis.Diagonal (F*finUnary T.matrix*F.conjTranspose) ∨
        CompactAxis.Antidiagonal (F*finUnary T.matrix*F.conjTranspose) := by
  obtain ⟨F,d,hF,hd,hFa⟩ := nonzero_vector_to_axis a ha
  have hFa' : F.mulVec a = d • axisBasisVector := by
    rw [hFa]
    ext i
    fin_cases i <;> simp [axisBasisVector]
  refine ⟨F,hF,?_⟩
  intro T hT
  obtain ⟨t,N,ht,hN,he⟩ := exists_normalized_actualUnary hG T hT
  have hm := conjugate_axis_preserving_monomial a ha F hF d hd hFa' N hN (hfix T hT N hN t ht he)
  rw [he,Matrix.mul_smul,Matrix.smul_mul] at hm
  exact monomial_of_smul t ht _ hm

/-- Original compact coherent hypotheses reduce to octahedral rays or the
common-frame monomial case needed by nonharmonic contraction rigidity. -/
theorem octahedron_or_common_monomial_frame {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    HasBlochOctahedron (DaggerLibrary.library G) ∨
    ∃ F : QubitMatrix, IsUnitary F ∧
      ∀ T : Gadget (DaggerLibrary.library G) 1 1, T.matrix.det ≠ 0 →
        CompactAxis.Diagonal (F*finUnary T.matrix*F.conjTranspose) ∨
        CompactAxis.Antidiagonal (F*finUnary T.matrix*F.conjTranspose) := by
  rcases octahedron_or_axis_fixed hG hcoh g hg with ho | ⟨a,ha,_,hfix⟩
  · exact Or.inl ho
  · exact Or.inr (exists_common_monomial_frame hG a ha hfix)

end AmplitudeNorm.CompactUnary
