import AmplitudeNorm.CompiledResourceSize
import PlanarHom.UnaryPolynomialMachines

/-! A fixed unary depth offset converts geometric compiler accuracy to requested
dyadic precision, with a genuine FP preprocessing machine and linear word length. -/
namespace AmplitudeNorm.CompilerPrecisionSchedule
open PlanarHom Complexity

 theorem exists_offset (C : ℝ) : ∃ N : ℕ, ∀ p : ℕ,
    C * (1 / 3 : ℝ)^(N+p) ≤ (1 / 2 : ℝ)^p := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hp := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) N
  have hbound : C ≤ (3 : ℝ)^N := by norm_num at hp; linarith
  have hbase : C * (1 / 3 : ℝ)^N ≤ 1 := by
    rw [one_div_pow, mul_one_div]
    exact (div_le_one (pow_pos (by norm_num : (0 : ℝ) < 3) N)).mpr hbound
  refine ⟨N, ?_⟩
  intro p
  rw [pow_add, ← mul_assoc]
  calc
    (C * (1 / 3 : ℝ)^N) * (1 / 3 : ℝ)^p ≤ 1 * (1 / 3 : ℝ)^p :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ ≤ (1 / 2 : ℝ)^p := by
      rw [one_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) p

 theorem fp_precision_offset (f : ℕ → List ℕ)
    (hf : FP BitEncoding.unaryNat BitEncoding.nat.list f) (N : ℕ) :
    FP BitEncoding.unaryNat BitEncoding.nat.list (fun p => f (N+p)) :=
  (UnaryPolynomialMachines.fp_offset N).comp hf

/-- The same emitted word function, preprocessed by an actual unary machine,
meets dyadic precision at linear depth. `error` can be vector or operator error. -/
theorem dyadic_compiler {t : ℕ} (f : ℕ → List ℕ)
    (hf : FP BitEncoding.unaryNat BitEncoding.nat.list f)
    (error : List (Fin t) → ℝ) (C : ℝ)
    (hcorrect : ∀ d, ∃ w : List (Fin t), f d = w.map Fin.val ∧ w.length = d ∧
      error w ≤ C * (1 / 3 : ℝ)^d) :
    ∃ N : ℕ, FP BitEncoding.unaryNat BitEncoding.nat.list (fun p => f (N+p)) ∧
      ∀ p, ∃ w : List (Fin t), f (N+p) = w.map Fin.val ∧ w.length = N+p ∧
        error w ≤ (1 / 2 : ℝ)^p := by
  obtain ⟨N, hN⟩ := exists_offset C
  refine ⟨N, fp_precision_offset f hf N, ?_⟩
  intro p
  obtain ⟨w, hw, hl, he⟩ := hcorrect (N+p)
  exact ⟨w, hw, hl, he.trans (hN p)⟩

end AmplitudeNorm.CompilerPrecisionSchedule
