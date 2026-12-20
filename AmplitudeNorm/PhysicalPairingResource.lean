import AmplitudeNorm.PhysicalSectorHopping

namespace AmplitudeNorm.PhysicalPairingResource
open SelectedSectorWords ExactSectorPreservation OddSupportTransfer CircuitTensor GadgetTensor

noncomputable def even (a b : ℂ) (y : Bits 2) : ℂ :=
  if y 0 = y 1 then (if y 0 then b else a) else 0

theorem even_state_form {G : Library} (hG : ¬ G.HasForwardCoherence) (S : Gadget G 0 2)
    (h00 : S.matrix ![false,false] Fin.elim0 ≠ 0)
    (h11 : S.matrix ![true,true] Fin.elim0 ≠ 0) :
    ∀ y x, S.matrix y x = even (S.matrix ![false,false] Fin.elim0)
      (S.matrix ![true,true] Fin.elim0) y := by
  have h01 : S.matrix ![false,true] Fin.elim0 = 0 := by
    by_contra h01
    apply hG
    refine ⟨pinSecond S true,?_,?_⟩
    · simpa only [pinSecond_matrix] using h01
    · simpa only [pinSecond_matrix] using h11
  have h10 : S.matrix ![true,false] Fin.elim0 = 0 := by
    by_contra h10
    apply hG
    refine ⟨pinSecond S false,?_,?_⟩
    · simpa only [pinSecond_matrix] using h00
    · simpa only [pinSecond_matrix] using h10
  intro y x
  have hx : x=Fin.elim0 := Subsingleton.elim _ _
  subst x
  have hy : y = ![y 0,y 1] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hy]
  cases h0 : y 0 <;> cases h1 : y 1 <;> simp [even,h0,h1,h01,h10]

private theorem bool_pairing (a b c d : Bool) (hp : xor a b = xor c d)
    (hw : (if a then 1 else 0 : ℕ)+(if b then 1 else 0) ≠
      (if c then 1 else 0)+(if d then 1 else 0)) :
    (a=false ∧ b=false ∧ c=true ∧ d=true) ∨
    (a=true ∧ b=true ∧ c=false ∧ d=false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Failure of the weight-preserving branch yields an actual even pair state. -/
theorem even_cup_of_not_weight {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hW : ¬ AllSelectedWeight G) :
    ∃ S : Gadget G 0 2, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ y x, S.matrix y x = even a b y := by
  classical
  unfold AllSelectedWeight Conserves at hW
  push_neg at hW
  obtain ⟨T,hT,y,x,hentry,hweight⟩ := hW
  obtain ⟨c,hc,hnear⟩ := hT
  have hd : ∀ z, T.matrix z z ≠ 0 := by
    intro z hz
    have hn := hnear z
    simp [hz] at hn
  have hp : parity2 y=parity2 x := by
    by_contra hp
    exact hentry (parity_entry_zero hG T hd x y hp)
  have hw : (if y 0 then 1 else 0 : ℕ)+(if y 1 then 1 else 0) ≠
      (if x 0 then 1 else 0)+(if x 1 then 1 else 0) := by
    simpa only [weight,Fin.sum_univ_two] using hweight
  have hyv : y = ![y 0,y 1] := by funext i; fin_cases i <;> rfl
  have hxv : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  have hpair := bool_pairing (y 0) (y 1) (x 0) (x 1) hp hw
  have hex : ∃ S : Gadget G 0 2, S.matrix ![false,false] Fin.elim0 ≠ 0 ∧
      S.matrix ![true,true] Fin.elim0 ≠ 0 := by
    rcases hpair with ⟨hy0,hy1,hx0,hx1⟩ | ⟨hy0,hy1,hx0,hx1⟩
    · refine ⟨T.pinInput ![true,true],?_,?_⟩
      · have hyy := hyv
        have hxx := hxv
        simp only [hy0,hy1] at hyy
        simp only [hx0,hx1] at hxx
        simpa only [Gadget.pinInput_matrix,hyy,hxx] using hentry
      · simpa only [Gadget.pinInput_matrix] using hd ![true,true]
    · refine ⟨T.pinInput ![false,false],?_,?_⟩
      · simpa only [Gadget.pinInput_matrix] using hd ![false,false]
      · have hyy := hyv
        have hxx := hxv
        simp only [hy0,hy1] at hyy
        simp only [hx0,hx1] at hxx
        simpa only [Gadget.pinInput_matrix,hyy,hxx] using hentry
  obtain ⟨S,h00,h11⟩ := hex
  exact ⟨S,_,_,h00,h11,even_state_form hG S h00 h11⟩

/-- Contract an even cup with an odd cap, using only tensor and serial composition. -/
noncomputable def pairFlip {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0) : Gadget G 1 1 :=
  GadgetComposition.compose (tensor cup (GadgetNetwork.identity G 1))
    (tensor (GadgetNetwork.identity G 1) cap)

noncomputable def anti (p q : ℂ) : QMatrix 1 :=
  fun y x => if y 0 then (if x 0 then 0 else q) else (if x 0 then p else 0)

private theorem univ_three : (Finset.univ : Finset (Bits 3)) =
    {![false,false,false], ![false,false,true], ![false,true,false], ![false,true,true],
     ![true,false,false], ![true,false,true], ![true,true,false], ![true,true,true]} := by decide

theorem pairFlip_matrix {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0) (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = even a b y)
    (hcap : ∀ y x, cap.matrix y x = OddResourceInverse.odd c d x) :
    (pairFlip cup cap).matrix = anti (a*c) (b*d) := by
  classical
  ext y x
  simp only [pairFlip,GadgetComposition.compose_matrix,Matrix.mul_apply,tensor_matrix,
    matrixTensor,GadgetNetwork.identity_matrix,hcup,hcap,Matrix.one_apply]
  have hx : x = fun _ => x 0 := by funext i; exact congrArg x (Subsingleton.elim _ _)
  have hy : y = fun _ => y 0 := by funext i; exact congrArg y (Subsingleton.elim _ _)
  conv_lhs => rw [hx,hy]
  cases hxx : x 0 <;> cases hyy : y 0 <;>
    simp [univ_three,even,OddResourceInverse.odd,anti,left,right,Function.comp_def,
      funext_iff,Fin.forall_fin_succ,hxx,hyy] <;> ring

theorem anti_square (p q : ℂ) : anti p q * anti p q = (p*q) • (1 : QMatrix 1) := by
  classical
  ext y x
  have hx : x = fun _ => x 0 := by funext i; exact congrArg x (Subsingleton.elim _ _)
  have hy : y = fun _ => y 0 := by funext i; exact congrArg y (Subsingleton.elim _ _)
  rw [Matrix.mul_apply]
  have hu : (Finset.univ : Finset (Bits 1)) = {fun _ => false,fun _ => true} := by decide
  rw [hu]
  conv_rhs => rw [hx,hy]
  cases hxx : x 0 <;> cases hyy : y 0 <;>
    simp [anti,hxx,hyy,Matrix.one_apply,funext_iff] <;> ring

/-- The pairing branch supplies an actual invertible antidiagonal unary,
whose own second use is its exact projective inverse. -/
theorem actual_antidiagonal {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (hW : ¬ AllSelectedWeight G) :
    ∃ F : Gadget G 1 1, ∃ p q : ℂ, p ≠ 0 ∧ q ≠ 0 ∧ F.matrix = anti p q ∧
      F.matrix*F.matrix=(p*q) • (1 : QMatrix 1) := by
  obtain ⟨cup,a,b,ha,hb,hcup⟩ := even_cup_of_not_weight hG hW
  obtain ⟨_,cap,c,d,e,f,hc,hd,he,hf',_,hcap⟩ := PhysicalOddExistence.exists_odd_resources hG hf
  refine ⟨pairFlip cup cap,a*e,b*f,mul_ne_zero ha he,mul_ne_zero hb hf',
    pairFlip_matrix cup cap a b e f hcup hcap,?_⟩
  rw [pairFlip_matrix cup cap a b e f hcup hcap,anti_square]

end AmplitudeNorm.PhysicalPairingResource
