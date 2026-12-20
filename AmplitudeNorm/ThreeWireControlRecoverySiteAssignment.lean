import AmplitudeNorm.ThreeWireControlRecoverySiteSplit

/-! Algebraic site assignment for transported unary Pauli pairs. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

theorem atSite_injective (i : Fin n) : Function.Injective (atSite i) := by
  intro A B h
  have hh := congrArg (siteView i) h
  rw [siteView_atSite_same, siteView_atSite_same] at hh
  ext a b
  have he := congrArg (fun M : Matrix (Bool × OtherBits i) (Bool × OtherBits i) ℂ =>
    M (a,fun _ => false) (b,fun _ => false)) hh
  simpa [Matrix.kronecker, Matrix.kroneckerMap_apply] using he

theorem atSite_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    atSite i (A*B) = atSite i A * atSite i B := by
  apply (siteView i).injective
  rw [map_mul, siteView_atSite_same, siteView_atSite_same, siteView_atSite_same,
    kronecker_product, mul_one]

theorem atSite_one (i : Fin n) : atSite i 1 = 1 := by
  apply (siteView i).injective
  rw [map_one, siteView_atSite_same]
  ext ⟨a,s⟩ ⟨b,t⟩
  by_cases hab : a=b <;> by_cases hst : s=t <;>
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, hab, hst]

theorem atSite_commute (i j : Fin n) (hij : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  have h : ⁅atSite i A, atSite j B⁆ = 0 := by
    change ⁅atSite i A, productMatrix (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) j B)⁆ = 0
    rw [atSite_bracket]
    have he : (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) j B) i = 1 := by
      simp [Function.update_of_ne hij]
    change productMatrix (Function.update (Function.update (fun _ => 1) j B) i
      ⁅A, Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) j B i⁆) = 0
    rw [he]
    have hz : ⁅A, (1 : Matrix Bool Bool ℂ)⁆ = 0 := by change A*1-1*A=0; simp
    rw [hz]
    ext y x
    simp [productMatrix_update_apply]
  exact sub_eq_zero.mp h

theorem product_zero_of_commute_anticommute {ι : Type*} [Fintype ι]
    (M N : Matrix ι ι ℂ) (hc : M*N=N*M) (ha : M*N=-(N*M)) : M*N=0 := by
  ext y x
  have h1 := congrArg (fun P : Matrix ι ι ℂ => P y x) hc
  have h2 := congrArg (fun P : Matrix ι ι ℂ => P y x) ha
  change (M*N) y x = -(N*M) y x at h2
  change (M*N) y x = 0
  linear_combination (h1 + h2) / 2

/-- Anticommuting invertible local images must act on the same output wire. -/
theorem same_site_of_anticommute (i j : Fin n) (A B : Matrix Bool Bool ℂ)
    (hA : atSite i A * atSite i A = 1) (hB : atSite j B * atSite j B = 1)
    (hanti : atSite i A * atSite j B = -(atSite j B * atSite i A)) : i = j := by
  by_contra hij
  have hz := product_zero_of_commute_anticommute _ _ (atSite_commute i j hij A B) hanti
  have hh : (atSite i A * atSite j B) * (atSite j B * atSite i A) = 1 := by
    calc
      _ = atSite i A * (atSite j B * atSite j B) * atSite i A := by simp only [mul_assoc]
      _ = 1 := by rw [hB, mul_one, hA]
  rw [hz, zero_mul] at hh
  exact zero_ne_one hh

/-- Polarization of the scalar-square identity gives a scalar anticommutator. -/
theorem binary_traceless_anticommutator (A C : Matrix Bool Bool ℂ)
    (hA : Matrix.trace A = 0) (hC : Matrix.trace C = 0) :
    ∃ r : ℂ, A*C+C*A = r • (1 : Matrix Bool Bool ℂ) := by
  have ha : A true true = -A false false := by
    apply eq_neg_of_add_eq_zero_left
    simpa [Matrix.trace] using hA
  have hc : C true true = -C false false := by
    apply eq_neg_of_add_eq_zero_left
    simpa [Matrix.trace] using hC
  refine ⟨2*A false false*C false false + A false true*C true false + C false true*A true false, ?_⟩
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, ha, hc] <;> ring

/-- A traceless binary matrix commuting with two anticommuting involutions is
zero. This replaces an unproved local-centralizer assertion in site injection. -/
theorem binary_pair_centralizer (A B C : Matrix Bool Bool ℂ)
    (hAt : Matrix.trace A = 0) (hCt : Matrix.trace C = 0)
    (hAA : A*A=1) (hBB : B*B=1) (hAB : A*B=-(B*A))
    (hAC : A*C=C*A) (hBC : B*C=C*B) : C=0 := by
  obtain ⟨r,hr⟩ := binary_traceless_anticommutator A C hAt hCt
  have hc : C = (r/2) • A := by
    have hh := congrArg (fun M : Matrix Bool Bool ℂ => A*M) hr
    have he : A*(A*C+C*A) = C+C := by
      rw [mul_add, ← mul_assoc, hAA, one_mul, ← hAC, ← mul_assoc, hAA, one_mul]
    rw [he, Matrix.mul_smul, mul_one] at hh
    ext a b
    have h := congrArg (fun M : Matrix Bool Bool ℂ => M a b) hh
    change C a b + C a b = r * A a b at h
    change C a b = (r/2) * A a b
    linear_combination h / 2
  have hanti : C*B=-(B*C) := by
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, hAB, smul_neg]
  have hz := product_zero_of_commute_anticommute C B hBC.symm hanti
  calc
    C = C*(B*B) := by rw [hBB, mul_one]
    _ = 0 := by rw [← mul_assoc, hz, zero_mul]

theorem productMatrix_trace (A : Fin n → Matrix Bool Bool ℂ) :
    Matrix.trace (productMatrix A) = ∏ i, Matrix.trace (A i) := by
  change (∑ x : Bits n, ∏ i, A i (x i) (x i)) = ∏ i, ∑ b : Bool, A i b b
  exact (Fintype.prod_sum (fun i b => A i b b)).symm

theorem atSite_trace_zero (i : Fin n) (A : Matrix Bool Bool ℂ) (ht : Matrix.trace A = 0) :
    Matrix.trace (atSite i A) = 0 := by
  rw [atSite, productMatrix_trace]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [Function.update_self] using ht

theorem localX_square : localX * localX = 1 := by
  ext a b
  cases a <;> cases b <;> norm_num [localX, lower, raise, Matrix.mul_apply, Matrix.single_apply]

theorem z_square : z * z = 1 := by
  ext a b
  cases a <;> cases b <;> norm_num [z, Matrix.mul_apply, Matrix.diagonal_apply]

theorem localX_z_anticommute : localX*z=-(z*localX) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [localX, lower, raise, z, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]

theorem localX_trace : Matrix.trace localX = 0 := by
  norm_num [localX, lower, raise, Matrix.trace, Matrix.single_apply]

theorem z_trace : Matrix.trace z = 0 := by
  norm_num [z, Matrix.trace, Matrix.diagonal_apply]

/-- Any trace-preserving algebra automorphism whose local X/Z images remain
in the local Pauli space sends each input Pauli pair to one output site. -/
theorem local_pair_images (Φ : QMatrix n ≃ₐ[ℂ] QMatrix n)
    (htrace : ∀ M, Matrix.trace (Φ M) = Matrix.trace M)
    (hlocal : ∀ i, Φ (atSite i localX) ∈ localPauliSpace n ∧ Φ (atSite i z) ∈ localPauliSpace n)
    (i : Fin n) : ∃ j : Fin n, ∃ A B : Matrix Bool Bool ℂ,
      Matrix.trace A = 0 ∧ Matrix.trace B = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      A*A=1 ∧ B*B=1 ∧ A*B=-(B*A) ∧
      Φ (atSite i localX) = atSite j A ∧ Φ (atSite i z) = atSite j B := by
  have hx : Φ (atSite i localX) * Φ (atSite i localX) = 1 := by
    rw [← map_mul, ← atSite_mul, localX_square, atSite_one, map_one]
  have hz : Φ (atSite i z) * Φ (atSite i z) = 1 := by
    rw [← map_mul, ← atSite_mul, z_square, atSite_one, map_one]
  have hanti : Φ (atSite i localX) * Φ (atSite i z) = -(Φ (atSite i z) * Φ (atSite i localX)) := by
    rw [← map_mul, ← map_mul, ← atSite_mul, ← atSite_mul, localX_z_anticommute]
    have hn : atSite i (-(z*localX)) = -(atSite i (z*localX)) := by
      simpa only [neg_one_smul] using atSite_complex_smul i (-1) (z*localX)
    rw [hn, map_neg]
  obtain ⟨j,A,hAt,hAn,hA⟩ := local_involution_single_site (Φ (atSite i localX)) (hlocal i).1
    (by rw [htrace]; exact atSite_trace_zero i _ localX_trace) (by simpa only [pow_two] using hx)
  obtain ⟨k,B,hBt,hBn,hB⟩ := local_involution_single_site (Φ (atSite i z)) (hlocal i).2
    (by rw [htrace]; exact atSite_trace_zero i _ z_trace) (by simpa only [pow_two] using hz)
  rw [hA] at hx
  rw [hB] at hz
  rw [hA, hB] at hanti
  have hjk := same_site_of_anticommute j k A B hx hz hanti
  subst k
  have hAA : A*A=1 := atSite_injective j (by rw [atSite_mul, atSite_one]; exact hx)
  have hBB : B*B=1 := atSite_injective j (by rw [atSite_mul, atSite_one]; exact hz)
  have hAB : A*B=-(B*A) := by
    apply atSite_injective j
    rw [atSite_mul]
    have hn : atSite j (-(B*A)) = -(atSite j (B*A)) := by
      simpa only [neg_one_smul] using atSite_complex_smul j (-1) (B*A)
    rw [hn, atSite_mul]
    exact hanti
  exact ⟨j,A,B,hAt,hBt,hAn,hBn,hAA,hBB,hAB,hA,hB⟩

/-- Different input Pauli algebras cannot be assigned the same output site. -/
theorem local_pair_assignment_injective (Φ : QMatrix n ≃ₐ[ℂ] QMatrix n)
    (p : Fin n → Fin n) (A B : Fin n → Matrix Bool Bool ℂ)
    (hAt : ∀ i, Matrix.trace (A i) = 0) (hAn : ∀ i, A i ≠ 0)
    (hAA : ∀ i, A i*A i=1) (hBB : ∀ i, B i*B i=1)
    (hAB : ∀ i, A i*B i=-(B i*A i))
    (hX : ∀ i, Φ (atSite i localX)=atSite (p i) (A i))
    (hZ : ∀ i, Φ (atSite i z)=atSite (p i) (B i)) : Function.Injective p := by
  intro i j hp
  by_contra hij
  have hXX : A i*A j=A j*A i := by
    apply atSite_injective (p i)
    simp only [atSite_mul]
    have hxj : Φ (atSite j localX)=atSite (p i) (A j) := by rw [hX j, hp]
    rw [← hX i, ← hxj, ← map_mul, ← map_mul, atSite_commute i j hij]
  have hZX : B i*A j=A j*B i := by
    apply atSite_injective (p i)
    simp only [atSite_mul]
    have hxj : Φ (atSite j localX)=atSite (p i) (A j) := by rw [hX j, hp]
    rw [← hZ i, ← hxj, ← map_mul, ← map_mul, atSite_commute i j hij]
  exact hAn j (binary_pair_centralizer (A i) (B i) (A j) (hAt i) (hAt j)
    (hAA i) (hBB i) (hAB i) hXX hZX)

end AmplitudeNorm.ThreeWireControlRecovery
