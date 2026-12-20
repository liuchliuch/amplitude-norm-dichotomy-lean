import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic

/-!
# Generic extraction and composition error estimates

These are analytic implications, not a construction of a physical extraction
circuit. In particular, the contraction hypothesis on the resource-to-operator
map is an explicit premise. No existence of that map, tensor-product
realization, invariant sector, or extraction certificate is asserted here.
The data spaces below are unrestricted: none of the estimates restricts the
input to an encoded subspace. They apply in particular to complex Hilbert spaces.
-/

namespace AmplitudeNorm.ExtractionError

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {R E F G : Type*}
variable [NormedAddCommGroup R] [NormedSpace 𝕜 R]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A contractive linear extraction map sends resource-vector error to
operator-norm error on the full data-input space. -/
theorem extraction_error (extract : R →L[𝕜] (E →L[𝕜] F))
    (hcontract : ‖extract‖ ≤ 1) (actual target : R) :
    ‖extract actual - extract target‖ ≤ ‖actual - target‖ := by
  rw [← map_sub]
  calc
    ‖extract (actual - target)‖ ≤ ‖extract‖ * ‖actual - target‖ :=
      extract.le_opNorm _
    _ ≤ 1 * ‖actual - target‖ :=
      mul_le_mul_of_nonneg_right hcontract (norm_nonneg _)
    _ = ‖actual - target‖ := one_mul _

/-- Quantified on every data vector, with no code-subspace assumption. -/
theorem extraction_error_on_vector (extract : R →L[𝕜] (E →L[𝕜] F))
    (hcontract : ‖extract‖ ≤ 1) (actual target : R) (v : E) :
    ‖extract actual v - extract target v‖ ≤ ‖actual - target‖ * ‖v‖ := by
  calc
    ‖extract actual v - extract target v‖ ≤
        ‖extract actual - extract target‖ * ‖v‖ :=
      (extract actual - extract target).le_opNorm v
    _ ≤ ‖actual - target‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right (extraction_error extract hcontract actual target)
        (norm_nonneg _)

/-- Removing a nonzero extraction scalar incurs its inverse norm. The lemma
also holds for zero under the field's convention for inverse zero. -/
theorem normalized_extraction_error
    (extract : R →L[𝕜] (E →L[𝕜] F)) (hcontract : ‖extract‖ ≤ 1)
    (actual target : R) (κ : 𝕜) :
    ‖κ⁻¹ • extract actual - κ⁻¹ • extract target‖ ≤
      ‖κ‖⁻¹ * ‖actual - target‖ := by
  rw [← smul_sub, norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_left (extraction_error extract hcontract actual target)
    (inv_nonneg.mpr (norm_nonneg κ))

/-- The two-stage telescoping estimate allows rectangular operators. -/
theorem composition_error (A A' : E →L[𝕜] F) (B B' : F →L[𝕜] G) :
    ‖B'.comp A' - B.comp A‖ ≤
      ‖B'‖ * ‖A' - A‖ + ‖B' - B‖ * ‖A‖ := by
  have identity : B'.comp A' - B.comp A =
      B'.comp (A' - A) + (B' - B).comp A := by
    ext x
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [identity]
  exact (norm_add_le _ _).trans
    (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))

/-- Each stage of a chain of contractions adds at most its local error. -/
theorem contraction_composition_error
    (A A' : E →L[𝕜] F) (B B' : F →L[𝕜] G)
    (hA : ‖A‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) :
    ‖B'.comp A' - B.comp A‖ ≤ ‖A' - A‖ + ‖B' - B‖ := by
  calc
    _ ≤ ‖B'‖ * ‖A' - A‖ + ‖B' - B‖ * ‖A‖ := composition_error A A' B B'
    _ ≤ 1 * ‖A' - A‖ + ‖B' - B‖ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hB' (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
    _ = _ := by ring

/-- Compose a finite list, with its first map acting last. -/
def chain : List (E →L[𝕜] E) → E →L[𝕜] E
  | [] => ContinuousLinearMap.id 𝕜 E
  | A :: rest => A.comp (chain rest)

/-- A finite chain of contractions remains contractive. -/
theorem chain_norm_le_one (maps : List (E →L[𝕜] E))
    (h : ∀ A ∈ maps, ‖A‖ ≤ 1) : ‖chain maps‖ ≤ 1 := by
  induction maps with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons A rest ih =>
    have hA := h A (List.mem_cons_self)
    have hr := ih (fun B hB => h B (List.mem_cons_of_mem A hB))
    calc
      ‖chain (A :: rest)‖ ≤ ‖A‖ * ‖chain rest‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hA hr (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _

/-- Finite telescoping: the operator error of a chain of contractions is at
most the sum of its local errors. Pairs contain (ideal, actual) operators. -/
theorem chain_error_le_sum (pairs : List ((E →L[𝕜] E) × (E →L[𝕜] E)))
    (h : ∀ p ∈ pairs, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) :
    ‖chain (pairs.map Prod.snd) - chain (pairs.map Prod.fst)‖ ≤
      (pairs.map (fun p => ‖p.2 - p.1‖)).sum := by
  induction pairs with
  | nil => simp [chain]
  | cons p rest ih =>
    have hp := h p List.mem_cons_self
    have hr : ∀ q ∈ rest, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 :=
      fun q hq => h q (List.mem_cons_of_mem p hq)
    have ideal : ‖chain (rest.map Prod.fst)‖ ≤ 1 := by
      apply chain_norm_le_one
      intro A hA
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
      exact (hr q hq).1
    simp only [List.map_cons, List.sum_cons, chain]
    calc
      _ ≤ ‖chain (rest.map Prod.snd) - chain (rest.map Prod.fst)‖ +
          ‖p.2 - p.1‖ :=
        contraction_composition_error _ _ _ _ ideal hp.2
      _ ≤ (rest.map (fun q => ‖q.2 - q.1‖)).sum + ‖p.2 - p.1‖ :=
        add_le_add (ih hr) le_rfl
      _ = _ := add_comm _ _

end AmplitudeNorm.ExtractionError
