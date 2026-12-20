import AmplitudeNorm.OddProjectionOverlap
import AmplitudeNorm.MonomialFilter
import AmplitudeNorm.PositiveFilterClosure

namespace AmplitudeNorm.PhysicalOddExistence
open OddProjectionSeed OddProjectionOverlap OddResourceInverse

/-- Nonmonomial circuit semantics yield an actual odd-support seed in Γ. -/
theorem odd_seed_of_nonmonomial {G : Library} {n : ℕ}
    (C : Circuit (DaggerLibrary.library G) n) (hC : ¬ IsMonomial C.eval) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 2,
      S.matrix ![false,true] Fin.elim0 ≠ 0 ∧ S.matrix ![true,false] Fin.elim0 ≠ 0 := by
  cases n with
  | zero =>
    obtain ⟨x,y,z,hyz,hy,hz⟩ := exists_two_column_entries C hC
    exact (hyz (Subsingleton.elim _ _)).elim
  | succ n =>
    have hn : n+1 = 1+n := by omega
    revert C
    rw [hn]
    intro C hC
    obtain ⟨j,y,x,hyx,hp⟩ := exists_projector_offdiagonal C hC
    obtain ⟨k,hk⟩ : ∃ k, y k ≠ x k := by
      by_contra h
      push_neg at h
      exact hyx (funext h)
    exact exists_odd_seed_of_projector (projectorGadget C j) (complementGadget C j)
      (complementGadget_matrix C j) x y k hk hp

/-- A native gate is already a literal circuit, on its own ordered ports. -/
def nativeCircuit (G : Library) (g : Fin G.gateCount) : Circuit G (G.arity g) :=
  [⟨g,Function.Embedding.refl _⟩]

theorem nativeCircuit_eval (G : Library) (g : Fin G.gateCount) :
    (nativeCircuit G g).eval = G.matrix g := by
  classical
  simp only [nativeCircuit,Circuit.eval,Matrix.one_mul]
  ext y x
  simp [PlacedGate.matrix, Function.comp_def]

/-- A unary filter forces some native nonmonomial circuit. -/
theorem nonmonomial_circuit_of_filter {G : Library} (hfilter : G.HasUnaryFilter) :
    ∃ n, ∃ C : Circuit (DaggerLibrary.library G) n, ¬ IsMonomial C.eval := by
  have hnot : ¬ ∀ g, IsMonomial (G.matrix g) := by
    intro h
    exact G.not_hasUnaryFilter_of_monomial h hfilter
  push_neg at hnot
  obtain ⟨g,hg⟩ := hnot
  refine ⟨G.arity g,DaggerLibrary.embedCircuit (nativeCircuit G g),?_⟩
  simpa only [DaggerLibrary.embedCircuit_eval,nativeCircuit_eval] using hg

/-- Under the paper's hypotheses odd cups and caps exist as actual forward gadgets.
No inverse, sum or trace is used as a physical constructor. -/
theorem exists_odd_resources {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) :
    ∃ (cup : Gadget G 0 2) (cap : Gadget G 2 0) (a b c d : ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      (∀ y x, cup.matrix y x = odd a b y) ∧
      (∀ y x, cap.matrix y x = odd c d x) := by
  obtain ⟨n,C,hC⟩ := nonmonomial_circuit_of_filter hfilter
  obtain ⟨S,h01,h10⟩ := odd_seed_of_nonmonomial C hC
  exact OddSupportTransfer.exists_forward_odd_resources hG S h01 h10

/-- Every actual invertible diagonal unary has an actual exact projective inverse. -/
theorem diagonal_projective_inverse {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) (T : Gadget G 1 1) (t₀ t₁ : ℂ)
    (hT : T.matrix = Matrix.diagonal (fun x : Bits 1 => if x 0 then t₁ else t₀))
    (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0) :
    ∃ (S : Gadget G 1 1) (s : ℂ), s ≠ 0 ∧
      S.matrix * T.matrix = s • (1 : QMatrix 1) ∧
      T.matrix * S.matrix = s • (1 : QMatrix 1) := by
  obtain ⟨cup,cap,a,b,c,d,ha,hb,hc,hd,hcup,hcap⟩ := exists_odd_resources hG hfilter
  exact OddResourceInverse.exact_projective_inverse cup cap T a b c d t₀ t₁
    hcup hcap hT ha hb hc hd ht₀ ht₁

/-- The generated positive-ratio subgroup has no extra, unrealizable elements. -/
theorem actual_ratio_iff {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) (u : ℝˣ) :
    u ∈ FilteredCircuitProbabilities.positiveRatioGroup G ↔
      FilteredCircuitProbabilities.PositiveUnaryRatio G u := by
  obtain ⟨cup,cap,a,b,c,d,ha,hb,hc,hd,hcup,hcap⟩ := exists_odd_resources hG hfilter
  exact PhysicalRatioGroup.mem_positiveRatioGroup_iff cup cap a b c d hcup hcap ha hb hc hd u

/-- Full positive diagonal projective approximation by forward physical gadgets,
with all odd-resource hypotheses discharged by actual constructions. -/
theorem all_positive_diagonals {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    PositiveFilterClosure.positiveDiagonal α β ∈
      closure (PositiveFilterClosure.scalarSaturated G) := by
  obtain ⟨cup,cap,a,b,c,d,ha,hb,hc,hd,hcup,hcap⟩ := exists_odd_resources hG hfilter
  apply PositiveFilterClosure.positive_diagonal_forward_closure hG hfilter
    (DaggerLibrary.embedGadget cup) (DaggerLibrary.embedGadget cap) a b c d
    ?_ ?_ ha hb hc hd hα hβ
  · intro y x
    simpa only [DaggerLibrary.embedGadget_matrix] using hcup y x
  · intro y x
    simpa only [DaggerLibrary.embedGadget_matrix] using hcap y x

/-- The diagonal one-parameter family required for the next control stage. -/
theorem all_z_filters {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) (t : ℝ) :
    PositiveFilterClosure.positiveDiagonal (Real.exp t) (Real.exp (-t)) ∈
      closure (PositiveFilterClosure.scalarSaturated G) :=
  all_positive_diagonals hG hfilter (Real.exp_pos t) (Real.exp_pos (-t))

end AmplitudeNorm.PhysicalOddExistence
