import AmplitudeNorm.CompactPositiveProjection
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

noncomputable section
namespace AmplitudeNorm.ComputationalReflectionAlgebra
open scoped ComplexOrder
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
 theorem commute_of_compression_idempotent (P Q : Matrix ι ι ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (hA : (P*Q*P)*(P*Q*P)=P*Q*P) : P*Q=Q*P := by
  have hg : (Q*P-P*Q*P)ᴴ*(Q*P-P*Q*P)=0 := by
    simp only [conjTranspose_sub,conjTranspose_mul,hP,hQ]
    have he : (P*Q-P*(Q*P))*(Q*P-P*Q*P) =
        P*(Q*Q)*P - (P*Q*P)*(P*Q*P) := by
      rw [show P*(Q*P)=P*Q*P by simp [mul_assoc]]
      simp only [sub_mul,mul_sub]
      simp only [mul_assoc, ← mul_assoc P P, hPP]
      abel
    rw [he,hQQ,hA,sub_self]
  have hz : Q*P-P*Q*P=0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hg]; simp)
  have he : Q*P=P*Q*P := sub_eq_zero.mp hz
  have he' := congrArg Matrix.conjTranspose he
  simp only [conjTranspose_mul,hP,hQ] at he'
  calc P*Q = P*Q*P := by simpa only [mul_assoc] using he'
       _ = Q*P := he.symm

 theorem anticommute_of_half_compression (P Q : Matrix ι ι ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (htr : 2 * P.trace = (1 : Matrix ι ι ℂ).trace)
    (hA : 2 • (P*Q*P)=P) :
    (2 • P-1)*(2 • Q-1) = -((2 • Q-1)*(2 • P-1)) := by
  let S := 2 • Q - (1 : Matrix ι ι ℂ)
  have hSS : S*S=1 := by
    dsimp [S]
    simp only [two_smul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,hQQ]
    abel
  have hSH : Sᴴ=S := by simp only [S,two_smul,conjTranspose_sub,conjTranspose_add,hQ,conjTranspose_one]
  have hPSP : P*S*P=0 := by
    dsimp [S]
    simp only [two_smul,sub_mul,mul_sub,add_mul,mul_add,mul_one,hPP]
    have hh := hA
    simp only [two_smul] at hh
    rw [hh,sub_self]
  let T := P*S+S*P-S
  have hTH : Tᴴ=T := by dsimp [T]; simp [hP,hSH,add_comm]
  have hTT : T*T=1-P-S*P*S := by
    dsimp [T]
    have e : (P*S+S*P-S)*(P*S+S*P-S) =
        P*S*P*S + S*(P*S*P) + P*(S*S)*P + S*(P*P)*S -
        P*(S*S) - S*P*S - S*P*S - (S*S)*P + S*S := by noncomm_ring
    rw [e,hPSP,hPP,hSS]
    simp only [zero_mul,mul_zero,mul_one,one_mul,hPP]
    abel
  have htrS : (S*P*S).trace=P.trace := by
    rw [trace_mul_cycle, hSS,one_mul]
  have hz : T=0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [hTH,hTT,trace_sub,trace_sub,htrS]
    linear_combination -htr)
  have hz' : P*S+S*P=S := sub_eq_zero.mp hz
  change (2 • P-1)*S = -(S*(2 • P-1))
  simp only [two_smul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]
  have hh : P*S+S*P-S=0 := hz
  calc
    P*S+P*S-S = 2 • (P*S+S*P-S) - (S*P+S*P-S) := by abel
    _ = -(S*P+S*P-S) := by rw [hh]; simp

/-- Complementary scalar-square compressions at balanced overlap force the two
orthogonal reflections to commute or anticommute. -/
 theorem reflection_dichotomy (P Q : Matrix ι ι ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (htr : 2 * P.trace = (1 : Matrix ι ι ℂ).trace)
    (hoverlap : 2 * (P*Q).trace = P.trace)
    (α β : ℂ) (hA : (P*Q*P)*(P*Q*P)=α • (P*Q*P))
    (hB : (P-P*Q*P)*(P-P*Q*P)=β • (P-P*Q*P)) :
    (2 • P-1)*(2 • Q-1) = (2 • Q-1)*(2 • P-1) ∨
    (2 • P-1)*(2 • Q-1) = -((2 • Q-1)*(2 • P-1)) := by
  have commute_result (hc : P*Q=Q*P) :
      (2 • P-1)*(2 • Q-1) = (2 • Q-1)*(2 • P-1) := by
    simp only [two_smul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,hc]
    abel
  by_cases ht : P.trace = 0
  · have hz : P=0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hP,hPP,ht])
    exact Or.inl (commute_result (by simp [hz]))
  have hPA : P*(P*Q*P)=P*Q*P := by simp [← mul_assoc,hPP]
  have hAP : (P*Q*P)*P=P*Q*P := by simp [mul_assoc,hPP]
  have hB' : P - P*Q*P - P*Q*P + α • (P*Q*P) = β • (P-P*Q*P) := by
    rw [sub_mul,mul_sub,mul_sub,hPP,hPA,hAP,hA] at hB
    calc
      _ = P - P*Q*P - (P*Q*P - α • (P*Q*P)) := by abel
      _ = _ := hB
  have hrel : (1-β) • P = (2-α-β) • (P*Q*P) := by
    ext i j
    have hh := congrFun (congrFun hB' i) j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at *
    linear_combination hh
  have htraceA : (P*Q*P).trace = (P*Q).trace := by
    rw [trace_mul_cycle,hPP]
  have htrace := congrArg Matrix.trace hrel
  simp only [trace_smul,htraceA,smul_eq_mul] at htrace
  have hab : (α-β)*P.trace=0 := by
    linear_combination 2*htrace + (2-α-β)*hoverlap
  have he : α=β := sub_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right ht)
  subst β
  have hrel' : (1-α) • (P - 2 • (P*Q*P))=0 := by
    calc
      (1-α) • (P - 2 • (P*Q*P)) = (1-α) • P - (2-α-α) • (P*Q*P) := by module
      _ = 0 := sub_eq_zero.mpr hrel
  rcases smul_eq_zero.mp hrel' with hα | hhalf
  · have ha : α=1 := by linear_combination -hα
    rw [ha,one_smul] at hA
    exact Or.inl (commute_result (commute_of_compression_idempotent P Q hP hQ hPP hQQ hA))
  · exact Or.inr (anticommute_of_half_compression P Q hP hQ hPP hQQ htr
      (sub_eq_zero.mp hhalf).symm)

/-- Real nonnegative scalar-square witnesses are enough. The trace of `Q` itself
is not needed: half rank of `P` and quarter overlap already suffice. -/
 theorem reflection_dichotomy_of_scalar_squares (P Q : Matrix ι ι ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (htr : P.trace = (1 : Matrix ι ι ℂ).trace / 2)
    (hoverlap : (P*Q).trace = (1 : Matrix ι ι ℂ).trace / 4)
    (hA : ∃ α : ℝ, 0 ≤ α ∧ (P*Q*P)*(P*Q*P)=(α : ℂ) • (P*Q*P))
    (hB : ∃ β : ℝ, 0 ≤ β ∧ (P-P*Q*P)*(P-P*Q*P)=(β : ℂ) • (P-P*Q*P)) :
    (2 • P-1)*(2 • Q-1) = (2 • Q-1)*(2 • P-1) ∨
    (2 • P-1)*(2 • Q-1) = -((2 • Q-1)*(2 • P-1)) := by
  obtain ⟨α, _, hA⟩ := hA
  obtain ⟨β, _, hB⟩ := hB
  apply reflection_dichotomy P Q hP.eq hQ.eq hPP hQQ
      (by rw [htr]; ring) (by rw [hoverlap,htr]; ring) (α : ℂ) (β : ℂ) hA hB

/-- The zero gadget is allowed; nonzero gadgets have a strictly positive square scale. -/
 theorem physical_square_scalar_nonneg {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) n n) (hp : T.matrix.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ T.matrix*T.matrix=(c : ℂ) • T.matrix := by
  by_cases hz : T.matrix=0
  · exact ⟨0,le_rfl,by simp [hz]⟩
  · obtain ⟨c,hc,he⟩ := CompactPositiveProjection.gadget_square_scalar hcoh hf hn T hp hz
    exact ⟨c,le_of_lt hc,he⟩

/-- Computational reflection rigidity from actual positive gadget compositions.
No reflection, subtraction, or normalization is added to the physical gate library. -/
 theorem physical_reflection_dichotomy {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (P Q D : Gadget (DaggerLibrary.library G) n n)
    (hD : D.matrix=1-Q.matrix)
    (hP : P.matrix.IsHermitian) (hQ : Q.matrix.IsHermitian)
    (hPP : P.matrix*P.matrix=P.matrix) (hQQ : Q.matrix*Q.matrix=Q.matrix)
    (htr : P.matrix.trace = (1 : QMatrix n).trace / 2)
    (hoverlap : (P.matrix*Q.matrix).trace = (1 : QMatrix n).trace / 4) :
    (2 • P.matrix-1)*(2 • Q.matrix-1) = (2 • Q.matrix-1)*(2 • P.matrix-1) ∨
    (2 • P.matrix-1)*(2 • Q.matrix-1) = -((2 • Q.matrix-1)*(2 • P.matrix-1)) := by
  have hQpos : Q.matrix.PosSemidef := by
    simpa only [hQ.eq,hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q.matrix
  have hDpos : (1-Q.matrix).PosSemidef := by
    have he : (1-Q.matrix)ᴴ*(1-Q.matrix)=1-Q.matrix := by
      simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hQ.eq]
      noncomm_ring [hQQ]
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1-Q.matrix)
    rwa [he] at hh
  let A := GadgetComposition.compose (GadgetComposition.compose P Q) P
  let B := GadgetComposition.compose (GadgetComposition.compose P D) P
  have hAm : A.matrix=P.matrix*Q.matrix*P.matrix := by
    simp only [A,GadgetComposition.compose_matrix,mul_assoc]
  have hBm : B.matrix=P.matrix-P.matrix*Q.matrix*P.matrix := by
    simp only [B,GadgetComposition.compose_matrix,hD,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,hPP,mul_assoc]
  have hApos : A.matrix.PosSemidef := by
    rw [hAm]
    simpa only [hP.eq] using hQpos.conjTranspose_mul_mul_same P.matrix
  have hBpos : B.matrix.PosSemidef := by
    rw [hBm]
    have hh := hDpos.conjTranspose_mul_mul_same P.matrix
    simpa only [hP.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,hPP] using hh
  apply reflection_dichotomy_of_scalar_squares P.matrix Q.matrix hP hQ hPP hQQ htr hoverlap
  · simpa only [hAm] using physical_square_scalar_nonneg hcoh hf hn A hApos
  · simpa only [hBm] using physical_square_scalar_nonneg hcoh hf hn B hBpos

end AmplitudeNorm.ComputationalReflectionAlgebra
