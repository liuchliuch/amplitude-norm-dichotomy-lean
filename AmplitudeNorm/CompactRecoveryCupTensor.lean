import AmplitudeNorm.CompactRecoveryActualChoi

/-! Tensoring actual Choi cups with explicit boundary regrouping. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor GadgetTensor LiveWireNetwork SharedRailBracket
variable {m n : ℕ}

def choiShuffle (m n : ℕ) : Fin ((m+m)+(n+n)) ≃ Fin ((m+n)+(m+n)) :=
  finSumFinEquiv.symm |>.trans
    ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumSumSumComm (Fin m) (Fin m) (Fin n) (Fin n)).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))

theorem choiShuffle_join (a b : Bits m) (c d : Bits n) :
    join (join a c) (join b d) ∘ choiShuffle m n = join (join a b) (join c d) := by
  have hadd (k : ℕ) (j : Fin k) : j.addNat k = Fin.natAdd k j := by
    ext
    simp [Nat.add_comm]
  have hsum (k : ℕ) (j : Fin k) : (finSumFinEquiv.symm (j.addNat k) : Fin k ⊕ Fin k) = Sum.inr j := by
    rw [hadd, finSumFinEquiv_symm_apply_natAdd]
  have happend (k : ℕ) (u v : Bits k) (j : Fin k) : Fin.append u v (j.addNat k) = v j := by
    rw [hadd]
    exact Fin.append_right u v j
  apply bits_ext
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [choiShuffle, left, right, join, hsum, happend, Equiv.sumSumSumComm]
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [choiShuffle, left, right, join, hsum, happend, Equiv.sumSumSumComm]

def tensorChoiCups {G : Library} (C : Gadget G 0 (m+m)) (D : Gadget G 0 (n+n)) :
    Gadget G 0 ((m+n)+(m+n)) :=
  rewire (GadgetTensor.tensor C D) (Equiv.refl _) (choiShuffle m n)

theorem tensorChoiCups_vector {G : Library} (C : Gadget G 0 (m+m)) (D : Gadget G 0 (n+n))
    (W : QMatrix m) (V : QMatrix n) (c d : ℂ)
    (hC : (fun x => C.matrix x Fin.elim0) = c • choiVector W)
    (hD : (fun x => D.matrix x Fin.elim0) = d • choiVector V) :
    (fun x => (tensorChoiCups C D).matrix x Fin.elim0) =
      (c*d) • choiVector (matrixTensor W V) := by
  funext x
  let a := (x ∘ left (m+n) (m+n)) ∘ left m n
  let b := (x ∘ right (m+n) (m+n)) ∘ left m n
  let e := (x ∘ left (m+n) (m+n)) ∘ right m n
  let f := (x ∘ right (m+n) (m+n)) ∘ right m n
  have hx : x = join (join a e) (join b f) := by
    dsimp [a,b,e,f]
    simp only [join_split]
  rw [hx]
  simp only [tensorChoiCups, rewire_matrix, Equiv.coe_refl, Function.comp_id, choiShuffle_join]
  have h := GadgetTensor.tensor_matrix_join C D Fin.elim0 (join a b) Fin.elim0 (join e f)
  have hc := congrFun hC (join a b)
  have hd := congrFun hD (join e f)
  rw [show (Fin.elim0 : Bits 0) = join (Fin.elim0 : Bits 0) (Fin.elim0 : Bits 0) by exact Subsingleton.elim _ _, h, hc, hd]
  simp only [Pi.smul_apply, smul_eq_mul, choiVector, matrixTensor, join_left, join_right]
  ring

theorem matrixTensor_unitary (W : QMatrix m) (V : QMatrix n)
    (hWl : W.conjTranspose*W = 1) (hWr : W*W.conjTranspose = 1)
    (hVl : V.conjTranspose*V = 1) (hVr : V*V.conjTranspose = 1) :
    (matrixTensor W V).conjTranspose*matrixTensor W V = 1 ∧
      matrixTensor W V*(matrixTensor W V).conjTranspose = 1 := by
  constructor
  · rw [matrixTensor_conjTranspose, matrixTensor_mul, hWl, hVl, matrixTensor_one]
  · rw [matrixTensor_conjTranspose, matrixTensor_mul, hWr, hVr, matrixTensor_one]

end AmplitudeNorm.CompactRecovery
