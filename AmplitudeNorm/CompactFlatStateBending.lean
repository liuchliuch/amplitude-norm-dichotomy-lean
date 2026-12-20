import AmplitudeNorm.CompactFlatState
import AmplitudeNorm.PhysicalOddExistence

/-! Actual balanced odd resources turn every rectangular gadget into a state,
one input at a time. All physical constructions are tensor and composition. -/
noncomputable section
namespace AmplitudeNorm.CompactFlatState
open CircuitTensor CompactUnary LiveWireNetwork CompactFlatProbability CompactFlatUnary
open OddResourceInverse PhysicalOddExistence
open scoped BigOperators

/-- Nonmonomial native structure supplies a balanced odd cup in the actual
adjoint completion. Balance follows from state flatness, with scale retained. -/
theorem exists_balanced_odd_cup {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) :
    ∃ (S : Gadget (DaggerLibrary.library G) 0 2) (a b : ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ Complex.normSq a = Complex.normSq b ∧
      ∀ y x, S.matrix y x = odd a b y := by
  push Not at hn
  obtain ⟨g,hg⟩ := hn
  have hC : ¬ IsMonomial (DaggerLibrary.embedCircuit (nativeCircuit G g)).eval := by
    simpa only [DaggerLibrary.embedCircuit_eval,nativeCircuit_eval] using hg
  obtain ⟨S,h01,h10⟩ := odd_seed_of_nonmonomial _ hC
  refine ⟨S,_,_,h01,h10,?_,OddSupportTransfer.dagger_state_odd_form hcoh S h01 h10⟩
  exact state_flat hcoh hf S _ _ (ne_of_gt (Complex.normSq_pos.mpr h01)) (ne_of_gt (Complex.normSq_pos.mpr h10))

/-- Prepare one odd pair beside the remaining inputs and consume its first
leg at the final input of T. Its second leg remains as a new output. -/
def bendLast {G : Library} {m n : ℕ} (cup : Gadget G 0 2) (T : Gadget G (m+1) n) :
    Gadget G m (n+1) :=
  GadgetComposition.compose (GadgetTensor.tensor (GadgetNetwork.identity G m) cup)
    (GadgetTensor.tensor (m := m+1) (n := n) (p := 1) (q := 1) T (GadgetNetwork.identity G 1))

 theorem join_pair {m : ℕ} (x : Bits m) (p : Bits 2) :
    join x p = join (n := m+1) (m := 1) (Fin.snoc x (p 0)) (fun _ => p 1) := by
  have hp : p = Fin.cons (p 0) (fun _ => p 1) := by
    ext i
    fin_cases i <;> rfl
  rw [hp]
  exact Fin.append_right_cons x (p 0) (fun _ => p 1)

 theorem bendLast_matrix {G : Library} {m n : ℕ}
    (cup : Gadget G 0 2) (T : Gadget G (m+1) n) (a b : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (x : Bits m) (y : Bits n) (v : Bool) :
    (bendLast cup T).matrix (join y (fun _ => v)) x =
      T.matrix y (Fin.snoc x (!v)) * (if v then a else b) := by
  classical
  rw [bendLast,GadgetComposition.compose_matrix,Matrix.mul_apply]
  rw [sum_bits_join (n := m) (m := 2)]
  have hs (z : Bits m) (p : Bits 2) :
      (GadgetTensor.tensor (GadgetNetwork.identity G m) cup).matrix (join (n := m) (m := 2) z p) x =
        (1 : QMatrix m) z x * odd a b p := by
    have h := GadgetTensor.tensor_matrix_join (GadgetNetwork.identity G m) cup
      x z Fin.elim0 p
    have hj : join x Fin.elim0 = x := by
      ext i
      exact Fin.append_left x Fin.elim0 i
    simpa only [hj,GadgetNetwork.identity_matrix,hcup] using h
  have ht (z : Bits m) (p : Bits 2) :
      (GadgetTensor.tensor (m := m+1) (n := n) (p := 1) (q := 1)
        T (GadgetNetwork.identity G 1)).matrix (join y (fun _ => v)) (join (n := m) (m := 2) z p) =
      T.matrix y (Fin.snoc z (p 0)) * (1 : QMatrix 1) (fun _ => v) (fun _ => p 1) := by
    rw [join_pair (m := m)]
    simpa only [GadgetNetwork.identity_matrix] using
      GadgetTensor.tensor_matrix_join T (GadgetNetwork.identity G 1)
        (Fin.snoc z (p 0)) y (fun _ => p 1) (fun _ => v)
  simp only [hs,ht,Matrix.one_apply]
  rw [Finset.sum_comm]
  simp only [ite_mul,mul_ite,mul_zero,mul_one]
  have hu : (Finset.univ : Finset (Bits 2)) =
      {![false,false],![false,true],![true,false],![true,true]} := by decide
  cases v <;> simp [hu,odd,funext_iff,Fin.forall_fin_succ] <;>
    simp only [← funext_iff] <;> simp


/-- Entrywise flatness for rectangular matrices, with no normalization. -/
def MatrixFlat {ι κ : Type*} (M : Matrix ι κ ℂ) : Prop :=
  ∀ y x z w, M y x ≠ 0 → M z w ≠ 0 →
    Complex.normSq (M y x) = Complex.normSq (M z w)

 theorem matrix_flat_of_balanced_cup {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (cup : Gadget (DaggerLibrary.library G) 0 2)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Complex.normSq a = Complex.normSq b)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    {m n : ℕ} (T : Gadget (DaggerLibrary.library G) m n) : MatrixFlat T.matrix := by
  induction m generalizing n with
  | zero =>
    intro y x z w hy hz
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst x; subst w
    exact state_flat hcoh hf T y z
      (ne_of_gt (Complex.normSq_pos.mpr hy)) (ne_of_gt (Complex.normSq_pos.mpr hz))
  | succ m ih =>
    have hflat := ih (bendLast cup T)
    intro y x z w hy hz
    let weight (x : Bits (m+1)) := if !(x (Fin.last m)) then a else b
    have hn (x : Bits (m+1)) : weight x ≠ 0 := by unfold weight; split_ifs <;> assumption
    have hw (x : Bits (m+1)) : Complex.normSq (weight x) = Complex.normSq a := by
      unfold weight; split_ifs <;> simp_all
    have he (y : Bits n) (x : Bits (m+1)) :
        (bendLast cup T).matrix (join y (fun _ => !(x (Fin.last m)))) (Fin.init x) =
          T.matrix y x * weight x := by
      rw [bendLast_matrix cup T a b hcup]
      simp only [Bool.not_not,Fin.snoc_init_self,weight]
    have h := hflat
      (join y (fun _ => !(x (Fin.last m)))) (Fin.init x)
      (join z (fun _ => !(w (Fin.last m)))) (Fin.init w)
      (by rw [he]; exact mul_ne_zero hy (hn x))
      (by rw [he]; exact mul_ne_zero hz (hn w))
    simp only [he,Complex.normSq_mul,hw] at h
    exact mul_right_cancel₀ (ne_of_gt (Complex.normSq_pos.mpr ha)) h

/-- The paper's flat-gadgets conclusion, proved using only original hypotheses
and the existence of one native nonmonomial gate. -/
theorem gadget_flat {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g))
    {m n : ℕ} (T : Gadget (DaggerLibrary.library G) m n) : MatrixFlat T.matrix := by
  obtain ⟨cup,a,b,ha,hb,hab,hcup⟩ := exists_balanced_odd_cup hcoh hf hn
  exact matrix_flat_of_balanced_cup hcoh hf cup a b ha hb hab hcup T

end AmplitudeNorm.CompactFlatState
