import AmplitudeNorm.CompactUnaryActualPair

/-! Five-ray simultaneous detection for two binary tensor minors. This is
only the grid step of the ternary-resource argument: five available rays are
an explicit hypothesis, never inferred from coherence alone. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial
variable {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]

theorem boundaryDet_weighted (A : Bool → Bool → (τ → Bool) → K) (i : τ) :
    IsWeightedHomogeneous (pairWeight i) (boundaryDet A) 2 :=
  ((boundaryPolynomial_weighted (A false false) i).mul
    (boundaryPolynomial_weighted (A true true) i)).sub
  ((boundaryPolynomial_weighted (A false true) i).mul
    (boundaryPolynomial_weighted (A true false) i))

/-- Product of two nonzero determinant witnesses has degree four in each
independent homogeneous boundary pair. -/
theorem two_boundaryDet_multihomogeneous
    (A B : Bool → Bool → (τ → Bool) → K) :
    ∀ a ∈ (boundaryDet A * boundaryDet B).support, ∀ i,
      a (i, false) + a (i, true) = 4 := by
  intro a ha i
  have h : IsWeightedHomogeneous (pairWeight i) (boundaryDet A * boundaryDet B) 4 :=
    (boundaryDet_weighted A i).mul (boundaryDet_weighted B i)
  simpa only [pairWeight_apply] using h (mem_support_iff.mp ha)

/-- Choose one common product of boundary rays preserving two nonzero minors.
The cardinality five assumption is part of the theorem. -/
theorem exists_two_nonzero_boundary_grid
    (A B : Bool → Bool → (τ → Bool) → K)
    (hA : boundaryDet A ≠ 0) (hB : boundaryDet B ≠ 0)
    (S : τ → Finset (K × K))
    (hnz : ∀ i v, v ∈ S i → ProjectiveGrid.NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → ProjectiveGrid.DistinctRays v w)
    (hcard : ∀ i, 5 ≤ (S i).card) :
    ∃ p : τ → K × K, (∀ i, p i ∈ S i) ∧ contractDet A p ≠ 0 ∧ contractDet B p ≠ 0 := by
  obtain ⟨p, hp, hne⟩ := ProjectiveGrid.exists_nonzero_on_ray_product_grid
    (fun _ : τ => 4) (boundaryDet A * boundaryDet B) (mul_ne_zero hA hB)
    (two_boundaryDet_multihomogeneous A B) S hnz hdist hcard
  rw [map_mul, eval_boundaryDet, eval_boundaryDet] at hne
  exact ⟨p, hp, (mul_ne_zero_iff.mp hne).1, (mul_ne_zero_iff.mp hne).2⟩

/-- Indexed form preserving the literal actual-boundary choice at each port. -/
theorem exists_two_nonzero_indexed_grid {q : ℕ} (hq : 5 ≤ q)
    (A B : Bool → Bool → (τ → Bool) → K)
    (hA : boundaryDet A ≠ 0) (hB : boundaryDet B ≠ 0)
    (F : τ → Fin q → K × K)
    (hn : ∀ i j, ProjectiveGrid.NonzeroRay (F i j))
    (hd : ∀ i, Pairwise (fun j k => ProjectiveGrid.DistinctRays (F i j) (F i k))) :
    ∃ j : τ → Fin q, contractDet A (fun i => F i (j i)) ≠ 0 ∧
      contractDet B (fun i => F i (j i)) ≠ 0 := by
  classical
  let S : τ → Finset (K × K) := fun i => Finset.univ.image (F i)
  have hinj (i : τ) : Function.Injective (F i) := by
    intro j k he
    by_contra hne
    exact hd i hne (by rw [he])
  obtain ⟨p, hp, hpa, hpb⟩ := exists_two_nonzero_boundary_grid A B hA hB S
    (by intro i v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hn i j)
    (by
      intro i v hv w hw hvw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      exact hd i (fun he => hvw (he ▸ rfl)))
    (by intro i; simpa [S, Finset.card_image_of_injective _ (hinj i)] using hq)
  have hex : ∀ i, ∃ j, F i j = p i := by
    intro i
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (hp i)
    exact ⟨j, he⟩
  choose j hj using hex
  exact ⟨j, by simpa only [hj] using hpa, by simpa only [hj] using hpb⟩

end AmplitudeNorm.CompactUnary
