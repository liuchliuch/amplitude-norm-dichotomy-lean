import AmplitudeNorm.CompactStabilizerOverlap

/-! Read-only recovery of the prior coset work, with independent declaration names.
Index-two signed Pauli cosets and the logical reflection equations used in
stabilizer superposition. Cardinality arguments refer to literal finite groups. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}
namespace SignedGroup

theorem resume_mul_left_injective (S : SignedGroup n) {P : QMatrix n} (hP : P ∈ S.carrier) :
    Function.Injective (fun Q : QMatrix n => P*Q) := by
  intro Q R h
  have he := congrArg (P * ·) h
  simpa only [← Matrix.mul_assoc,S.square hP,Matrix.one_mul] using he

theorem resume_coset_disjoint (S T : SignedGroup n) {P : QMatrix n}
    (hP : P∈S.carrier) (hPT : P∉T.carrier) :
    Disjoint (S.carrier∩T.carrier) ((S.carrier∩T.carrier).image (P * ·)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro Q hQ hQ'
  obtain ⟨R,hR,he⟩ := Finset.mem_image.mp hQ'
  have h := congrArg (· * R) he
  have hR' := (Finset.mem_inter.mp hR).2
  have hQ' := (Finset.mem_inter.mp hQ).2
  rw [Matrix.mul_assoc,T.square hR',Matrix.mul_one] at h
  exact hPT (h ▸ T.mul_mem Q hQ' R hR')

theorem resume_carrier_eq_two_cosets (S T : SignedGroup n)
    (hcard : S.carrier.card=2*(S.carrier∩T.carrier).card)
    {P : QMatrix n} (hP : P∈S.carrier) (hPT : P∉T.carrier) :
    S.carrier=(S.carrier∩T.carrier) ∪ ((S.carrier∩T.carrier).image (P * ·)) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · exact (Finset.mem_inter.mp h).1
    · obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp h
      exact S.mul_mem P hP R (Finset.mem_inter.mp hR).1
  · rw [Finset.card_union_of_disjoint (S.resume_coset_disjoint T hP hPT),
      Finset.card_image_of_injective _ (S.resume_mul_left_injective hP),hcard]
    omega

theorem resume_double_average_mulVec (S T : SignedGroup n)
    (hcard : S.carrier.card=2*(S.carrier∩T.carrier).card)
    {P : QMatrix n} (hP : P∈S.carrier) (hPT : P∉T.carrier)
    (w : Bits n → ℂ) (hw : ∀Q∈S.carrier∩T.carrier,Q.mulVec w=w) :
    (2 : ℂ) • S.average.mulVec w=w+P.mulVec w := by
  classical
  have hc : ((S.carrier∩T.carrier).card : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (S.inter T).card_pos
  have hs : (∑Q∈S.carrier,Q).mulVec w=
      ((S.carrier∩T.carrier).card : ℂ) • (w+P.mulVec w) := by
    nth_rw 1 [S.resume_carrier_eq_two_cosets T hcard hP hPT]
    rw [Finset.sum_union (S.resume_coset_disjoint T hP hPT),
      Finset.sum_image (S.resume_mul_left_injective hP).injOn,Matrix.add_mulVec,Matrix.sum_mulVec,
      Matrix.sum_mulVec]
    have h₁ : (∑Q∈S.carrier∩T.carrier,Q.mulVec w)= (S.carrier∩T.carrier).card • w := by
      calc
        _ = ∑ _Q∈S.carrier∩T.carrier,w := Finset.sum_congr rfl hw
        _ = _ := by simp
    have h₂ : (∑Q∈S.carrier∩T.carrier,(P*Q).mulVec w)=
        (S.carrier∩T.carrier).card • P.mulVec w := by
      calc
        _ = ∑ _Q∈S.carrier∩T.carrier,P.mulVec w :=
          Finset.sum_congr rfl (fun Q hQ => by rw [← Matrix.mulVec_mulVec,hw Q hQ])
        _ = _ := by simp
    rw [h₁,h₂,smul_add]
    simp only [Nat.cast_smul_eq_nsmul]
  rw [average,Matrix.smul_mulVec,hs,smul_smul,smul_smul,hcard,Nat.cast_mul,Nat.cast_ofNat]
  have he : (2 : ℂ)*((2 : ℂ)*((S.carrier∩T.carrier).card : ℂ))⁻¹*
      ((S.carrier∩T.carrier).card : ℂ)=1 := by field_simp
  rw [he,one_smul]

end SignedGroup

theorem resume_density_mulVec (v w : Bits n → ℂ) :
    (density v).mulVec w=overlap v w • v := by
  rw [density,Matrix.vecMulVec_mulVec]
  ext i
  change v i * overlap v w = overlap v w * v i
  exact mul_comm _ _

/-- Squared overlap one half forces an actual index-two common signed group. -/
theorem resume_half_overlap_index_two (S T : SignedGroup n)
    (hS : S.carrier.card=2^n) (hT : T.carrier.card=2^n)
    (v w : Bits n → ℂ) (hnv : IsNormalized v) (hnw : IsNormalized w)
    (hv : ∀P∈S.carrier,P.mulVec v=v) (hw : ∀Q∈T.carrier,Q.mulVec w=w)
    (ho : Complex.normSq (overlap v w)=1/2) :
    S.carrier.card=2*(S.carrier∩T.carrier).card ∧
    T.carrier.card=2*(S.carrier∩T.carrier).card := by
  have hon : overlap v w ≠ 0 := by intro h; simp [h] at ho
  have h := overlap_cardinality S T hS hT v w hnv hnw hv hw hon
  rw [ho] at h
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
  have hd : (2 : ℂ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  have he : (2 : ℂ)^n=2*((S.carrier∩T.carrier).card : ℂ) := by
    field_simp at h
    exact h
  have he' : 2^n=2*(S.carrier∩T.carrier).card := by exact_mod_cast he
  exact ⟨hS.trans he',hT.trans he'⟩

end AmplitudeNorm.CompactStabilizer
