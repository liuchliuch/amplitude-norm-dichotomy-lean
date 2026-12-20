import AmplitudeNorm.CompactUnarySymbolicBoundary
import AmplitudeNorm.CompactBoundaryTransport

/-! Select literal available boundaries on the finite projective grid and
obtain an actual full-rank two-qubit state, not a generic tensor specialization. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial CircuitTensor TensorFactorMinor StateTensorPolynomial
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Indexed version of the product-grid theorem; witnesses retain the index
of their available state, not just an equal coordinate representative. -/
theorem exists_nonzero_indexed_grid {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]
    {q : ℕ} (hq : 3 ≤ q) (A : Bool → Bool → (τ → Bool) → K)
    (hA : boundaryDet A ≠ 0) (F : τ → Fin q → K × K)
    (hn : ∀ i j, ProjectiveGrid.NonzeroRay (F i j))
    (hd : ∀ i, Pairwise (fun j k => ProjectiveGrid.DistinctRays (F i j) (F i k))) :
    ∃ j : τ → Fin q, contractDet A (fun i => F i (j i)) ≠ 0 := by
  classical
  let S : τ → Finset (K × K) := fun i => Finset.univ.image (F i)
  have hinj (i : τ) : Function.Injective (F i) := by
    intro j k he
    by_contra hne
    have hh := hd i hne
    exact hh (by rw [he])
  obtain ⟨p, hp, hdet⟩ := exists_nonzero_boundary_grid A hA S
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
  exact ⟨j, by simpa only [hj] using hdet⟩

def conjugateRay (v : ℂ × ℂ) : ℂ × ℂ := (star v.1, star v.2)

theorem nonzeroRay_conjugate (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v) :
    ProjectiveGrid.NonzeroRay (conjugateRay v) :=
  hv.elim (fun h => Or.inl (star_ne_zero.mpr h)) (fun h => Or.inr (star_ne_zero.mpr h))

theorem distinctRays_conjugate (v w : ℂ × ℂ) (h : ProjectiveGrid.DistinctRays v w) :
    ProjectiveGrid.DistinctRays (conjugateRay v) (conjugateRay w) := by
  intro he
  apply h
  have hs := congrArg star he
  simpa only [conjugateRay, star_mul, star_star, mul_comm] using hs

theorem join_pair_bits (a b : Bool) :
    join (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) = retainedBits a b ∘ finTwoEquiv := by
  ext i
  fin_cases i <;> rfl

/-- The actual coefficient determinant equals the homogeneous contraction
determinant, with exactly the output-effect conjugations present in the gadget. -/
theorem actual_contract_det {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) :
    (marginalFlatten (fun y => (CompactBoundary.contract T P Q order).matrix y Fin.elim0)).det =
      contractDet (tensorSlices (CompactBoundary.boundaryTensor T order))
        (fun i => (CompactBoundary.boundaryWeights P Q i false, CompactBoundary.boundaryWeights P Q i true)) := by
  rw [unary_det]
  simp only [marginalFlatten, join_pair_bits, CompactBoundary.contract_matrix_homogeneous,
    contractDet, boundaryContract, tensorSlices]
  have he (i : Fin r ⊕ Fin m) (b : Bool) :
      (if b then CompactBoundary.boundaryWeights P Q i true else CompactBoundary.boundaryWeights P Q i false) =
        CompactBoundary.boundaryWeights P Q i b := by cases b <;> rfl
  simp only [he]
  ring

/-- Any actual gadget with a nonzero symbolic retained determinant produces an
actual entangled pair using only the four derived available unary rays. -/
theorem actual_pair_of_symbolicDet {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence) {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (order : Fin (r+2) ≃ Fin n)
    (hminor : symbolicDet (tensorPolynomial (CompactBoundary.boundaryTensor T order)) ≠ 0) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 2,
      (marginalFlatten (fun y => S.matrix y Fin.elim0)).det ≠ 0 := by
  obtain ⟨F, hn, hd⟩ := exists_four_actual_rays hG hcoh
  let R : (Fin r ⊕ Fin m) → Fin 4 → ℂ × ℂ :=
    Sum.elim (fun _ j => conjugateRay (rayCoordinates (F j))) (fun _ j => rayCoordinates (F j))
  have hRn : ∀ i j, ProjectiveGrid.NonzeroRay (R i j) := by
    intro i j
    cases i
    · exact nonzeroRay_conjugate _ (hn j)
    · exact hn j
  have hRd : ∀ i, Pairwise (fun j k => ProjectiveGrid.DistinctRays (R i j) (R i k)) := by
    intro i j k hjk
    cases i
    · exact distinctRays_conjugate _ _ (hd hjk)
    · exact hd hjk
  obtain ⟨j, hj⟩ := exists_nonzero_indexed_grid (by decide : 3 ≤ 4)
    (tensorSlices (CompactBoundary.boundaryTensor T order))
    (boundaryDet_ne_zero_of_symbolicDet _ hminor) R hRn hRd
  let P : Fin m → Gadget (DaggerLibrary.library G) 0 1 := fun i => F (j (.inr i))
  let Q : Fin r → Gadget (DaggerLibrary.library G) 0 1 := fun i => F (j (.inl i))
  refine ⟨CompactBoundary.contract T P Q order, ?_⟩
  rw [actual_contract_det]
  convert hj using 1
  congr 1
  funext i
  cases i <;> rfl

/-- Any two distinct original output ports can be the final two ordered
ports. This reorders boundaries only, without adding a SWAP gate. -/
theorem exists_pair_order {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∃ r : ℕ, ∃ order : Fin (r+2) ≃ Fin n,
      order (right r 2 0) = i ∧ order (right r 2 1) = j := by
  classical
  have hn : 2 ≤ n := by
    by_contra h
    have hle : n ≤ 1 := by omega
    have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    exact hij (Fin.ext (hi0.trans hj0.symm))
  let r := n - 2
  have he : r + 2 = n := Nat.sub_add_cancel hn
  let e : Fin (r+2) ≃ Fin n := finCongr he
  let target : Fin 2 ↪ Fin n :=
    ⟨![i,j], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
  let source : Fin 2 ↪ Fin n := (right r 2).trans e.toEmbedding
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair source target source.injective target.injective
  exact ⟨r, e.trans σ, hσ 0, hσ 1⟩

/-- The entangled-pair extraction lemma for any actual entangling unitary
circuit, from the original no-filter hypothesis and actual coherence. -/
theorem actual_pair_of_entangling_unitary {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) n n) (hT : ¬ IsProductPreserving T.matrix)
    (hl : T.matrix.conjTranspose * T.matrix = 1)
    (hr : T.matrix * T.matrix.conjTranspose = 1) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 2,
      (marginalFlatten (fun y => S.matrix y Fin.elim0)).det ≠ 0 := by
  obtain ⟨i,j,hij,hminor⟩ := entangler_has_nonzero_output_minor T.matrix hT hl hr
  obtain ⟨r,order,hi,hj⟩ := exists_pair_order i j hij
  exact actual_pair_of_symbolicDet hG hcoh T order
    (CompactBoundary.boundaryTensor_symbolicDet_ne_zero_of_ports T order i j hi hj hij hminor)

/-- A single native gate as a literal full-boundary circuit gadget. -/
def nativeGadget (G : Library) (g : Fin G.gateCount) : Gadget G (G.arity g) (G.arity g) where
  width := G.arity g
  circuit := [⟨g, Function.Embedding.refl _⟩]
  inputPorts := Function.Embedding.refl _
  outputPorts := Function.Embedding.refl _
  initialBits := fun _ => false
  finalBits := fun _ => false

@[simp] theorem nativeGadget_matrix (G : Library) (g : Fin G.gateCount) :
    (nativeGadget G g).matrix = G.matrix g := by
  ext y x
  simp only [nativeGadget, Gadget.matrix, GadgetNetwork.fill_identity, Circuit.amplitude,
    Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, PlacedGate.matrix]
  simp [Function.comp_def]

/-- Compact-coherent entangled pair extraction from an entangling native gate.
All boundaries come from finite actual state gadgets, and all contractions are
actual acyclic circuits. -/
theorem exists_entangled_pair {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 2,
      (marginalFlatten (fun y => S.matrix y Fin.elim0)).det ≠ 0 := by
  let T := DaggerLibrary.embedGadget (nativeGadget G g)
  have ht : T.matrix = G.matrix g := by rw [DaggerLibrary.embedGadget_matrix, nativeGadget_matrix]
  apply actual_pair_of_entangling_unitary hG hcoh T
  · rwa [ht]
  · rw [ht]; exact G.left_unitary g
  · rw [ht]; exact G.right_unitary g

/-- The pair extracted from the original native entangler is automatically
maximally entangled by the independently proved actual marginal rigidity. -/
theorem exists_maximally_entangled_pair {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 2,
      (marginalFlatten (fun y => S.matrix y Fin.elim0)).det ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ marginalMatrix (fun y => S.matrix y Fin.elim0) = (c : ℂ) • 1 := by
  obtain ⟨S,hd⟩ := exists_entangled_pair hG hcoh g hg
  exact ⟨S,hd,entangled_pair_maximally_mixed hG S hd⟩

/-- The paper permits a coherent state only in forward closure. Openness of
its two nonzero coordinates supplies an actual coherent seed first. -/
theorem exists_maximally_entangled_pair_of_closure {G : Library} (hG : ¬ G.HasUnaryFilter)
    (v : Matrix (Bits 1) (Bits 0) ℂ)
    (hv : v ∈ closure (Set.range (fun S : Gadget G 0 1 => S.matrix)))
    (h₀ : v (fun _ => false) Fin.elim0 ≠ 0)
    (h₁ : v (fun _ => true) Fin.elim0 ≠ 0)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 2,
      (marginalFlatten (fun y => S.matrix y Fin.elim0)).det ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ marginalMatrix (fun y => S.matrix y Fin.elim0) = (c : ℂ) • 1 := by
  obtain ⟨T, ht₀, ht₁⟩ := actual_coherence_of_closure v hv h₀ h₁
  have hc : (DaggerLibrary.library G).HasForwardCoherence := by
    refine ⟨DaggerLibrary.embedGadget T, ?_, ?_⟩
    · simpa only [DaggerLibrary.embedGadget_matrix] using ht₀
    · simpa only [DaggerLibrary.embedGadget_matrix] using ht₁
  exact exists_maximally_entangled_pair hG hc g hg

end AmplitudeNorm.CompactUnary
