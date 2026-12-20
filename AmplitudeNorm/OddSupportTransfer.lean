import AmplitudeNorm.OddResourceInverse
import AmplitudeNorm.DaggerLibrary

namespace AmplitudeNorm.OddSupportTransfer
open OddResourceInverse

/-- Keep the first output port, pin the second, and retain the same circuit. -/
def firstPort : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

noncomputable def pinSecond {G : Library} (S : Gadget G 0 2) (b : Bool) : Gadget G 0 1 where
  width := S.width
  circuit := S.circuit
  inputPorts := S.inputPorts
  outputPorts := firstPort.trans S.outputPorts
  initialBits := S.initialBits
  finalBits := fillPorts S.outputPorts S.finalBits (fun _ => b)

theorem fill_first (b : Bool) (x : Bits 1) :
    fillPorts firstPort (fun _ => b) x = ![x 0,b] := by
  funext i
  fin_cases i
  · exact fillPorts_on_port firstPort (fun _ => b) x 0
  · apply fillPorts_off_port
    rintro ⟨j,hj⟩
    change (0 : Fin 2) = 1 at hj
    exact Fin.zero_ne_one hj

theorem pinSecond_matrix {G : Library} (S : Gadget G 0 2) (b : Bool)
    (x : Bits 1) (z : Bits 0) :
    (pinSecond S b).matrix x z = S.matrix ![x 0,b] z := by
  change S.circuit.amplitude _
    (fillPorts (firstPort.trans S.outputPorts)
      (fillPorts S.outputPorts S.finalBits (fun _ => b)) x) = _
  rw [GadgetComposition.fill_nested, fill_first]
  rfl

/-- No coherent unary forces exactly zero even entries whenever both odd entries
are nonzero. The contradictory unary is a genuine output-boundary pin. -/
theorem even_state_zero {G : Library} (hG : ¬ G.HasForwardCoherence)
    (S : Gadget G 0 2)
    (h01 : S.matrix ![false,true] Fin.elim0 ≠ 0)
    (h10 : S.matrix ![true,false] Fin.elim0 ≠ 0) :
    S.matrix ![false,false] Fin.elim0 = 0 ∧ S.matrix ![true,true] Fin.elim0 = 0 := by
  constructor
  · by_contra h00
    apply hG
    refine ⟨pinSecond S false, ?_, ?_⟩
    · simpa only [pinSecond_matrix] using h00
    · simpa only [pinSecond_matrix] using h10
  · by_contra h11
    apply hG
    refine ⟨pinSecond S true, ?_, ?_⟩
    · simpa only [pinSecond_matrix] using h01
    · simpa only [pinSecond_matrix] using h11

/-- Four coordinate equations determine the exact odd coefficient form. -/
theorem state_odd_form {G : Library} (hG : ¬ G.HasForwardCoherence)
    (S : Gadget G 0 2)
    (h01 : S.matrix ![false,true] Fin.elim0 ≠ 0)
    (h10 : S.matrix ![true,false] Fin.elim0 ≠ 0) :
    ∀ y x, S.matrix y x = odd (S.matrix ![false,true] Fin.elim0)
      (S.matrix ![true,false] Fin.elim0) y := by
  obtain ⟨h00,h11⟩ := even_state_zero hG S h01 h10
  intro y x
  have hx : x = Fin.elim0 := Subsingleton.elim _ _
  have hy : y = ![y 0,y 1] := by funext i; fin_cases i <;> rfl
  rw [hx,hy]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> simp [odd,h00,h11]

/-- Two nonzero matrix entries survive some actual forward approximation. -/
theorem forward_two_nonzero {G : Library} {m n : ℕ}
    (S : Gadget (DaggerLibrary.library G) m n)
    (y₀ y₁ : Bits n) (x₀ x₁ : Bits m)
    (h₀ : S.matrix y₀ x₀ ≠ 0) (h₁ : S.matrix y₁ x₁ ≠ 0) :
    ∃ T : Gadget G m n, T.matrix y₀ x₀ ≠ 0 ∧ T.matrix y₁ x₁ ≠ 0 := by
  let U : Set (Matrix (Bits n) (Bits m) ℂ) := {M | M y₀ x₀ ≠ 0 ∧ M y₁ x₁ ≠ 0}
  have hopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_ne.preimage (by fun_prop)
    · exact isOpen_ne.preimage (by fun_prop)
  obtain ⟨M,hU,hM⟩ := mem_closure_iff.mp (DaggerLibrary.gadget_mem_forward_closure S)
    U hopen ⟨h₀,h₁⟩
  obtain ⟨C,rfl⟩ := hM
  exact ⟨(DaggerLibrary.signedGadget S).realize C,hU⟩

/-- The auxiliary state is exactly odd, before any approximation. -/
theorem dagger_state_odd_form {G : Library} (hG : ¬ G.HasForwardCoherence)
    (S : Gadget (DaggerLibrary.library G) 0 2)
    (h01 : S.matrix ![false,true] Fin.elim0 ≠ 0)
    (h10 : S.matrix ![true,false] Fin.elim0 ≠ 0) :
    ∀ y x, S.matrix y x = odd (S.matrix ![false,true] Fin.elim0)
      (S.matrix ![true,false] Fin.elim0) y :=
  state_odd_form (DaggerLibrary.no_coherence hG) S h01 h10

/-- Forward effects are exactly odd as well: reverse their Γ embedding, then
apply the genuine state pinning argument in the no-coherence auxiliary library. -/
theorem cap_odd_form {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 2 0)
    (h01 : T.matrix Fin.elim0 ![false,true] ≠ 0)
    (h10 : T.matrix Fin.elim0 ![true,false] ≠ 0) :
    ∀ y x, T.matrix y x = odd (T.matrix Fin.elim0 ![false,true])
      (T.matrix Fin.elim0 ![true,false]) x := by
  let D := DaggerLibrary.daggerGadget (DaggerLibrary.embedGadget T)
  have hD : D.matrix = T.matrix.conjTranspose := by
    dsimp only [D]
    rw [DaggerLibrary.daggerGadget_matrix, DaggerLibrary.embedGadget_matrix]
  have hd01 : D.matrix ![false,true] Fin.elim0 ≠ 0 := by
    simpa [hD, Matrix.conjTranspose_apply] using h01
  have hd10 : D.matrix ![true,false] Fin.elim0 ≠ 0 := by
    simpa [hD, Matrix.conjTranspose_apply] using h10
  have hf := state_odd_form (DaggerLibrary.no_coherence hG) D hd01 hd10
  intro y x
  have hy : y = Fin.elim0 := Subsingleton.elim _ _
  have he := congrArg star (hf x Fin.elim0)
  rw [hy]
  simp only [hD, Matrix.conjTranspose_apply] at he
  have hstar (a b : ℂ) : star (odd a b x) = odd (star a) (star b) x := by
    unfold odd
    split_ifs <;> simp
  rw [hstar] at he
  simpa only [star_star] using he

/-- An auxiliary two-odd-entry state yields an actual forward odd state.
Nonzero entries survive openness; zero entries follow exactly from no coherence. -/
theorem exists_forward_odd_state {G : Library} (hG : ¬ G.HasForwardCoherence)
    (S : Gadget (DaggerLibrary.library G) 0 2)
    (h01 : S.matrix ![false,true] Fin.elim0 ≠ 0)
    (h10 : S.matrix ![true,false] Fin.elim0 ≠ 0) :
    ∃ (T : Gadget G 0 2) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ y x, T.matrix y x = odd a b y := by
  obtain ⟨T,ht01,ht10⟩ := forward_two_nonzero S ![false,true] ![true,false]
    Fin.elim0 Fin.elim0 h01 h10
  exact ⟨T,_,_,ht01,ht10,state_odd_form hG T ht01 ht10⟩

/-- Reversing the auxiliary state and approximating it supplies an actual forward
cap. No forward adjoint gate is assumed. -/
theorem exists_forward_odd_cap {G : Library} (hG : ¬ G.HasForwardCoherence)
    (S : Gadget (DaggerLibrary.library G) 0 2)
    (h01 : S.matrix ![false,true] Fin.elim0 ≠ 0)
    (h10 : S.matrix ![true,false] Fin.elim0 ≠ 0) :
    ∃ (T : Gadget G 2 0) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧
      ∀ y x, T.matrix y x = odd c d x := by
  have hd01 : (DaggerLibrary.daggerGadget S).matrix Fin.elim0 ![false,true] ≠ 0 := by
    simpa [DaggerLibrary.daggerGadget_matrix, Matrix.conjTranspose_apply] using h01
  have hd10 : (DaggerLibrary.daggerGadget S).matrix Fin.elim0 ![true,false] ≠ 0 := by
    simpa [DaggerLibrary.daggerGadget_matrix, Matrix.conjTranspose_apply] using h10
  obtain ⟨T,ht01,ht10⟩ := forward_two_nonzero (DaggerLibrary.daggerGadget S)
    Fin.elim0 Fin.elim0 ![false,true] ![true,false] hd01 hd10
  exact ⟨T,_,_,ht01,ht10,cap_odd_form hG T ht01 ht10⟩

/-- The precise forward resources required by the physical projective inverse. -/
theorem exists_forward_odd_resources {G : Library} (hG : ¬ G.HasForwardCoherence)
    (S : Gadget (DaggerLibrary.library G) 0 2)
    (h01 : S.matrix ![false,true] Fin.elim0 ≠ 0)
    (h10 : S.matrix ![true,false] Fin.elim0 ≠ 0) :
    ∃ (cup : Gadget G 0 2) (cap : Gadget G 2 0) (a b c d : ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      (∀ y x, cup.matrix y x = odd a b y) ∧
      (∀ y x, cap.matrix y x = odd c d x) := by
  obtain ⟨cup,a,b,ha,hb,hcup⟩ := exists_forward_odd_state hG S h01 h10
  obtain ⟨cap,c,d,hc,hd,hcap⟩ := exists_forward_odd_cap hG S h01 h10
  exact ⟨cup,cap,a,b,c,d,ha,hb,hc,hd,hcup,hcap⟩

end AmplitudeNorm.OddSupportTransfer
