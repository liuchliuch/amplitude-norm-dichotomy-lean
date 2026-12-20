import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! A finite probability lemma used by computational-ray rigidity. It is only
an algebraic lemma: the physical conditional-balance premises must be derived
from genuine state/effect gadgets. No probability oracle is postulated. -/
namespace AmplitudeNorm.CompactFlatProbability
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def Flat (f : ι → ℝ) : Prop := ∀ i j, f i ≠ 0 → f j ≠ 0 → f i=f j

theorem zero_of_sum_zero (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i,f i=0) (i : ι) : f i=0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp hs i (Finset.mem_univ i)

theorem sum_pos (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {i : ι} (hi : f i ≠ 0) : 0 < ∑ i,f i :=
  Finset.sum_pos' (fun j _ => hf j) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (hf i) (Ne.symm hi)⟩

/-- Flat conditional laws and a flat marginal force a flat joint law, provided
the split is deterministic or fair. Supports may overlap or be disjoint. -/
theorem flat_join (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hff : Flat f) (hgg : Flat g) (hm : Flat (fun i => f i+g i))
    (hb : (∑ i,f i)=0 ∨ (∑ i,g i)=0 ∨ (∑ i,f i)=(∑ i,g i)) :
    Flat (fun p : Bool × ι => if p.1 then g p.2 else f p.2) := by
  have cross : ∀ i j, f i ≠ 0 → g j ≠ 0 → f i=g j := by
    intro i j hi hj
    have hs : (∑ i,f i)=(∑ i,g i) := hb.resolve_left
      (ne_of_gt (sum_pos f hf hi)) |>.resolve_left (ne_of_gt (sum_pos g hg hj))
    by_cases ho : ∃ z, f z ≠ 0 ∧ g z ≠ 0
    · obtain ⟨z,hfz,hgz⟩ := ho
      have hsz : f z+g z ≠ 0 := ne_of_gt (by have := hf z; have := hg z; have := hfz; positivity)
      have same_support : ∀ k, f k=0 ↔ g k=0 := by
        intro k
        constructor
        · intro hk
          by_contra hn
          have he := hm k z (by simpa only [hk,zero_add] using hn) hsz
          have he' := hgg k z hn hgz
          apply hfz
          dsimp only at he
          linarith
        · intro hk
          by_contra hn
          have he := hm k z (by simpa only [hk,add_zero] using hn) hsz
          have he' := hff k z hn hfz
          apply hgz
          dsimp only at he
          linarith
      have hp : ∀ k, f k*g z=g k*f z := by
        intro k
        by_cases hk : f k=0
        · rw [hk,(same_support k).mp hk]; ring
        · rw [hff k z hk hfz,hgg k z (fun he => hk ((same_support k).mpr he)) hgz]
          ring
      have he : (∑ k,f k)*g z = (∑ k,g k)*f z := by
        simpa only [Finset.sum_mul] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => hp k)
      rw [←hs] at he
      have hez : g z=f z := mul_left_cancel₀ (ne_of_gt (sum_pos f hf hfz)) he
      exact (hff i z hi hfz).trans (hez.symm.trans (hgg j z hj hgz).symm)
    · have hgi : g i=0 := by by_contra hn; exact ho ⟨i,hi,hn⟩
      have hfj : f j=0 := by by_contra hn; exact ho ⟨j,hn,hj⟩
      have he := hm i j (by simpa [hgi] using hi) (by simpa [hfj] using hj)
      simpa [hgi,hfj] using he
  rintro ⟨b,i⟩ ⟨c,j⟩ hi hj
  cases b <;> cases c
  · exact hff i j hi hj
  · exact cross i j hi hj
  · exact (cross j i hj hi).symm
  · exact hgg i j hi hj


def slice {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) (b : Bool) : (Fin n → Bool) → ℝ :=
  fun x => f (Fin.cons b x)

/-- Recursively retain conditional laws and their marginal. This explicit
closure condition is stronger than fair nearest-neighbor support edges. -/
def Balanced : {n : ℕ} → ((Fin n → Bool) → ℝ) → Prop
  | 0, _ => True
  | n+1, f => Balanced (slice f false) ∧ Balanced (slice f true) ∧
      Balanced (fun x => slice f false x + slice f true x) ∧
      ((∑ x, slice f false x)=0 ∨ (∑ x, slice f true x)=0 ∨
       (∑ x, slice f false x)=(∑ x, slice f true x))

theorem balanced_flat {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hb : Balanced f) : Flat f := by
  induction n with
  | zero =>
    intro x y hx hy
    have h : x=y := Subsingleton.elim _ _
    rw [h]
  | succ n ih =>
    obtain ⟨h0,h1,hm,hs⟩ := hb
    have hf0 : ∀ x, 0 ≤ slice f false x := fun x => hf _
    have hf1 : ∀ x, 0 ≤ slice f true x := fun x => hf _
    have hfm : ∀ x, 0 ≤ slice f false x + slice f true x := fun x => add_nonneg (hf0 x) (hf1 x)
    have hj := flat_join (slice f false) (slice f true) hf0 hf1 (ih _ hf0 h0)
      (ih _ hf1 h1) (ih _ hfm hm) hs
    have hv (x : Fin (n+1) → Bool) :
        (if x 0 then slice f true (Fin.tail x) else slice f false (Fin.tail x)) = f x := by
      have he : Fin.cons (x 0) (Fin.tail x)=x := Fin.cons_self_tail x
      cases hx : x 0 <;> simpa only [hx,Bool.false_eq_true,ite_false,ite_true,slice] using congrArg f he
    intro x y hx hy
    have h := hj (x 0,Fin.tail x) (y 0,Fin.tail y)
    simpa only [hv] using h (by simpa only [hv] using hx) (by simpa only [hv] using hy)

end AmplitudeNorm.CompactFlatProbability
