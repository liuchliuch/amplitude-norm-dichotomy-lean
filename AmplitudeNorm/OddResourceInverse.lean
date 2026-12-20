import AmplitudeNorm.LiveWireNetwork
import Mathlib.Tactic

namespace AmplitudeNorm.OddResourceInverse
open CircuitTensor

/-- The four physically complementary choices cannot all lose an odd entry. -/
theorem complementary_pairs (h α β : ℂ) (hh : h ≠ 0) :
    (α ≠ 0 ∧ β ≠ 0) ∨ (h - α ≠ 0 ∧ -β ≠ 0) ∨
    (-α ≠ 0 ∧ h - β ≠ 0) ∨ (α - h ≠ 0 ∧ β - h ≠ 0) := by
  by_cases ha : α = 0 <;> by_cases hb : β = 0 <;> simp_all

/-- Exact coefficients, including the common physical scale, of an odd resource. -/
def odd (a b : ℂ) (x : Bits 2) : ℂ :=
  if x 0 = x 1 then 0 else if x 0 then b else a

/-- A directed cup, map and cap network. Only tensor and serial composition are used. -/
noncomputable def bend {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (T : Gadget G 1 1) : Gadget G 1 1 :=
  let start : Gadget G 1 3 := GadgetTensor.tensor cup (GadgetNetwork.identity G 1)
  let middle : Gadget G 3 3 := GadgetTensor.tensor (m := 1) (n := 1) (p := 2) (q := 2)
    (GadgetNetwork.identity G 1) (GadgetTensor.tensor T (GadgetNetwork.identity G 1))
  let finish : Gadget G 3 1 := GadgetTensor.tensor (m := 1) (n := 1) (p := 2) (q := 0)
    (GadgetNetwork.identity G 1) cap
  GadgetComposition.compose (GadgetComposition.compose start middle) finish

private theorem univ_three : (Finset.univ : Finset (Bits 3)) =
    {![false,false,false], ![false,false,true], ![false,true,false], ![false,true,true],
     ![true,false,false], ![true,false,true], ![true,true,false], ![true,true,true]} := by decide

private theorem unary_eq (x : Bits 1) : x = fun _ => x 0 := by
  funext i
  congr 1
  exact Subsingleton.elim _ _

theorem bend_diagonal {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (T : Gadget G 1 1) (a b c d t₀ t₁ : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (hT : T.matrix = Matrix.diagonal (fun x : Bits 1 => if x 0 then t₁ else t₀)) :
    (bend cup cap T).matrix = Matrix.diagonal
      (fun x : Bits 1 => if x 0 then b*c*t₀ else a*d*t₁) := by
  classical
  ext y x
  simp only [bend, GadgetComposition.compose_matrix, GadgetTensor.tensor_matrix,
    GadgetNetwork.identity_matrix, hT]
  simp only [Matrix.mul_apply, GadgetTensor.matrixTensor, hcup, hcap, Matrix.one_apply,
    Matrix.diagonal_apply]
  have hx := unary_eq x
  have hy := unary_eq y
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  cases x 0 <;> cases y 0 <;>
    simp [univ_three, odd, left, right, Function.comp_def,
      funext_iff, Fin.forall_fin_succ] <;> ring

/-- Port reversal does not require a native swap gate. -/
def reverseCup {G : Library} (cup : Gadget G 0 2) : Gadget G 0 2 :=
  LiveWireNetwork.reindex cup (Equiv.refl _) (Equiv.swap 0 1)

def reverseCap {G : Library} (cap : Gadget G 2 0) : Gadget G 2 0 :=
  LiveWireNetwork.reindex cap (Equiv.swap 0 1) (Equiv.refl _)

theorem odd_reverse (a b : ℂ) (x : Bits 2) :
    odd a b (x ∘ Equiv.swap 0 1) = odd b a x := by
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [odd, h₀, h₁]

theorem reverseCup_matrix {G : Library} (cup : Gadget G 0 2) (a b : ℂ)
    (h : ∀ y x, cup.matrix y x = odd a b y) :
    ∀ y x, (reverseCup cup).matrix y x = odd b a y := by
  intro y x
  rw [reverseCup, LiveWireNetwork.reindex_matrix, h, odd_reverse]

theorem reverseCap_matrix {G : Library} (cap : Gadget G 2 0) (c d : ℂ)
    (h : ∀ y x, cap.matrix y x = odd c d x) :
    ∀ y x, (reverseCap cap).matrix y x = odd d c x := by
  intro y x
  rw [reverseCap, LiveWireNetwork.reindex_matrix, h, odd_reverse]

/-- The inverse uses no inverse gate, adjoint, subtraction, or linear combination. -/
noncomputable def inverseGadget {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (T : Gadget G 1 1) : Gadget G 1 1 :=
  GadgetComposition.compose (bend cup cap T)
    (bend (reverseCup cup) (reverseCap cap) (GadgetNetwork.identity G 1))

theorem inverseGadget_matrix {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (T : Gadget G 1 1) (a b c d t₀ t₁ : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (hT : T.matrix = Matrix.diagonal (fun x : Bits 1 => if x 0 then t₁ else t₀)) :
    (inverseGadget cup cap T).matrix =
      (a*b*c*d) • Matrix.diagonal (fun x : Bits 1 => if x 0 then t₀ else t₁) := by
  have hid : (GadgetNetwork.identity G 1).matrix =
      Matrix.diagonal (fun x : Bits 1 => if x 0 then (1 : ℂ) else 1) := by
    simp [GadgetNetwork.identity_matrix, Matrix.diagonal_one]
  rw [inverseGadget, GadgetComposition.compose_matrix,
    bend_diagonal cup cap T a b c d t₀ t₁ hcup hcap hT,
    bend_diagonal (reverseCup cup) (reverseCap cap) (GadgetNetwork.identity G 1)
      b a d c 1 1 (reverseCup_matrix cup a b hcup) (reverseCap_matrix cap c d hcap) hid,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext x
  cases hx : x 0 <;> simp [smul_eq_mul, hx] <;> ring

/-- The two-sided physical inverse equation retains its exact, nonzero scale. -/
theorem exact_projective_inverse {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (T : Gadget G 1 1) (a b c d t₀ t₁ : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (hT : T.matrix = Matrix.diagonal (fun x : Bits 1 => if x 0 then t₁ else t₀))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0) :
    ∃ (S : Gadget G 1 1) (s : ℂ), s ≠ 0 ∧
      S.matrix * T.matrix = s • (1 : QMatrix 1) ∧
      T.matrix * S.matrix = s • (1 : QMatrix 1) := by
  refine ⟨inverseGadget cup cap T, a*b*c*d*t₀*t₁, by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) ht₀) ht₁, ?_, ?_⟩
  all_goals
    rw [inverseGadget_matrix cup cap T a b c d t₀ t₁ hcup hcap hT, hT,
      ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
    rw [show (1 : QMatrix 1) = Matrix.diagonal (fun _ => (1 : ℂ)) from Matrix.diagonal_one.symm,
      ← Matrix.diagonal_smul]
    congr 1
    funext x
    cases hx : x 0 <;> simp [smul_eq_mul, hx] <;> ring

/-- The same physical construction is the reciprocal diagonal, up to one known scalar. -/
theorem inverseGadget_reciprocal {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (T : Gadget G 1 1) (a b c d t₀ t₁ : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (hT : T.matrix = Matrix.diagonal (fun x : Bits 1 => if x 0 then t₁ else t₀))
    (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0) :
    (inverseGadget cup cap T).matrix = (a*b*c*d*t₀*t₁) •
      Matrix.diagonal (fun x : Bits 1 => if x 0 then t₁⁻¹ else t₀⁻¹) := by
  rw [inverseGadget_matrix cup cap T a b c d t₀ t₁ hcup hcap hT,
    ← Matrix.diagonal_smul, ← Matrix.diagonal_smul]
  congr 1
  funext x
  cases hx : x 0 <;> simp [smul_eq_mul, hx] <;> field_simp

end AmplitudeNorm.OddResourceInverse
