import AmplitudeNorm.ComputationalReflectionFamily

/-! Explicit odd-cap tests detect an odd XOR translation as a forbidden
coherent unary. Only actual endpoints, tensor, routing and composition occur. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor LiveWireNetwork CompactUnary OddResourceInverse CompactFlatState
open scoped BigOperators

def parity : {n : ℕ} → Bits n → Bool
  | 0, _ => false
  | _n+1, v => Bool.xor (v 0) (parity (Fin.tail v))

/-- Tensor a leading unary input with the remaining bundle in cons order. -/
def consTensor {G : Library} {n p q : ℕ} (A : Gadget G 1 p) (B : Gadget G n q) :
    Gadget G (n+1) (p+q) :=
  rewire (GadgetTensor.tensor A B) (finCongr (Nat.add_comm 1 n)) (Equiv.refl _)

 theorem consTensor_matrix {G : Library} {n p q : ℕ}
    (A : Gadget G 1 p) (B : Gadget G n q) (b : Bool) (x : Bits n) (y : Bits p) (z : Bits q) :
    (consTensor A B).matrix (join y z) (Fin.cons b x)=A.matrix y (fun _ => b)*B.matrix z x := by
  rw [consTensor,rewire_matrix]
  have he : Fin.cons b x ∘ finCongr (Nat.add_comm 1 n)=join (fun _ => b) x := by
    exact (Fin.append_left_eq_cons (fun _ : Fin 1 => b) x).symm
  simpa only [Equiv.coe_refl,Function.comp_id,he] using
    GadgetTensor.tensor_matrix_join A B (fun _ => b) y x z

 theorem translate_cons {n : ℕ} (v x : Bits n) (b c : Bool) :
    translate (Fin.cons b v) (Fin.cons c x)=Fin.cons (Bool.xor b c) (translate v x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem join_zero_zero (x y : Bits 0) : join x y=Fin.elim0 := by
  ext i
  exact Fin.elim0 i

/-- An even set of flipped bits can be consumed without killing either branch. -/
def EvenTest (G : Library) {n : ℕ} (v : Bits n) : Prop :=
  ∃ (F : Gadget G n 0) (x : Bits n) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
    F.matrix Fin.elim0 x=a ∧ F.matrix Fin.elim0 (translate v x)=b

/-- An odd set of flipped bits leaves two different computational unary rays. -/
def OddTest (G : Library) {n : ℕ} (v : Bits n) : Prop :=
  ∃ (F : Gadget G n 1) (x : Bits n) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
    (∀ y, F.matrix y x=if y 0=false then a else 0) ∧
    (∀ y, F.matrix y (translate v x)=if y 0=true then b else 0)

 theorem evenTest_zero (G : Library) (v : Bits 0) : EvenTest G v := by
  refine ⟨GadgetNetwork.identity G 0,Fin.elim0,1,1,one_ne_zero,one_ne_zero,?_,?_⟩
  all_goals simp [GadgetNetwork.identity_matrix,Subsingleton.elim (translate v Fin.elim0) Fin.elim0]

 theorem evenTest_cons_false {G : Library} {n : ℕ} {v : Bits n} (h : EvenTest G v) :
    EvenTest G (Fin.cons false v) := by
  obtain ⟨F,x,a,b,ha,hb,h0,h1⟩ := h
  refine ⟨consTensor (postselect G (fun _ => false)) F,Fin.cons false x,a,b,ha,hb,?_,?_⟩
  · have he := consTensor_matrix (postselect G (fun _ => false)) F false x Fin.elim0 Fin.elim0
    simpa [postselect_matrix,h0] using he
  · have he := consTensor_matrix (postselect G (fun _ => false)) F false (translate v x) Fin.elim0 Fin.elim0
    simpa [postselect_matrix,h1,translate_cons] using he

 theorem oddTest_cons_false {G : Library} {n : ℕ} {v : Bits n} (h : OddTest G v) :
    OddTest G (Fin.cons false v) := by
  obtain ⟨F,x,a,b,ha,hb,h0,h1⟩ := h
  refine ⟨consTensor (postselect G (fun _ => false)) F,Fin.cons false x,a,b,ha,hb,?_,?_⟩
  · intro y
    have he := consTensor_matrix (postselect G (fun _ => false)) F false x Fin.elim0 y
    simpa [postselect_matrix,h0] using he
  · intro y
    have he := consTensor_matrix (postselect G (fun _ => false)) F false (translate v x) Fin.elim0 y
    simpa [postselect_matrix,h1,translate_cons] using he

 theorem oddTest_cons_true {G : Library} {n : ℕ} {v : Bits n} (h : EvenTest G v) :
    OddTest G (Fin.cons true v) := by
  obtain ⟨F,x,a,b,ha,hb,h0,h1⟩ := h
  refine ⟨consTensor (GadgetNetwork.identity G 1) F,Fin.cons false x,a,b,ha,hb,?_,?_⟩
  · intro y
    have he := consTensor_matrix (GadgetNetwork.identity G 1) F false x y Fin.elim0
    have hy : y=(fun _ => false) ↔ y 0=false := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; ext i; simpa only [Subsingleton.elim i 0] using h
    simpa [GadgetNetwork.identity_matrix,Matrix.one_apply,h0,join,Fin.append_right_nil,hy] using he
  · intro y
    have he := consTensor_matrix (GadgetNetwork.identity G 1) F true (translate v x) y Fin.elim0
    have hy : y=(fun _ => true) ↔ y 0=true := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; ext i; simpa only [Subsingleton.elim i 0] using h
    simpa [GadgetNetwork.identity_matrix,Matrix.one_apply,h1,join,Fin.append_right_nil,hy,translate_cons] using he


 theorem tensor_identity_column {G : Library} {n : ℕ} (F : Gadget G n 1)
    (x : Bits n) (a : ℂ) (c b : Bool)
    (hF : ∀ z, F.matrix z x=if z 0=b then a else 0) (y : Bits 2) :
    (consTensor (GadgetNetwork.identity G 1) F).matrix y (Fin.cons c x)=
      if y=![c,b] then a else 0 := by
  have hy : join (fun _ : Fin 1 => y 0) (fun _ : Fin 1 => y 1)=y := by
    ext i
    fin_cases i <;> rfl
  have h := consTensor_matrix (GadgetNetwork.identity G 1) F c x
    (fun _ => y 0) (fun _ => y 1)
  rw [hy,GadgetNetwork.identity_matrix,hF] at h
  rw [h]
  simp only [Matrix.one_apply]
  have hc : (fun _ : Fin 1 => y 0)=(fun _ => c) ↔ y 0=c := by simp [funext_iff]
  have hp : y=![c,b] ↔ y 0=c ∧ y 1=b := by simp [funext_iff,Fin.forall_fin_succ]
  simp only [hc,hp]
  split_ifs <;> simp_all

 theorem compose_basis_column {G : Library} {m n p : ℕ}
    (T : Gadget G m n) (F : Gadget G n p) (x : Bits m) (z : Bits n) (a : ℂ)
    (hT : ∀ y, T.matrix y x=if y=z then a else 0) (w : Bits p) :
    (GadgetComposition.compose T F).matrix w x=F.matrix w z*a := by
  simp [GadgetComposition.compose_matrix,Matrix.mul_apply,hT]

 theorem evenTest_cons_true {G : Library} {n : ℕ} {v : Bits n}
    (cap : Gadget G 2 0) (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0)
    (hcap : ∀ y x, cap.matrix y x=odd c d x) (h : OddTest G v) :
    EvenTest G (Fin.cons true v) := by
  obtain ⟨F,x,a,b,ha,hb,h0,h1⟩ := h
  let T := consTensor (GadgetNetwork.identity G 1) F
  refine ⟨GadgetComposition.compose T cap,Fin.cons true x,d*a,c*b,
    mul_ne_zero hd ha,mul_ne_zero hc hb,?_,?_⟩
  · rw [compose_basis_column T cap (Fin.cons true x) ![true,false] a
      (tensor_identity_column F x a true false h0),hcap]
    simp [odd]
  · rw [translate_cons]
    change (GadgetComposition.compose T cap).matrix Fin.elim0 (Fin.cons false (translate v x))=c*b
    rw [compose_basis_column T cap (Fin.cons false (translate v x)) ![false,true] b
      (tensor_identity_column F (translate v x) b false true h1),hcap]
    simp [odd]

/-- Explicit directed tests consume paired flips and preserve a single
unpaired flip. This is an actual physical realization of the parity argument. -/
theorem parity_tests {G : Library} (cap : Gadget G 2 0) (c d : ℂ)
    (hc : c ≠ 0) (hd : d ≠ 0) (hcap : ∀ y x, cap.matrix y x=odd c d x)
    {n : ℕ} (v : Bits n) :
    (parity v=false → EvenTest G v) ∧ (parity v=true → OddTest G v) := by
  induction n with
  | zero =>
    exact ⟨fun _ => evenTest_zero G v,fun h => Bool.noConfusion h⟩
  | succ n ih =>
    have he : v=Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    obtain ⟨heven,hodd⟩ := ih (Fin.tail v)
    constructor
    · intro hp
      cases hb : v 0
      · have ht : parity (Fin.tail v)=false := by simpa [parity,hb] using hp
        rw [he,hb]
        exact evenTest_cons_false (heven ht)
      · have ht : parity (Fin.tail v)=true := by simpa [parity,hb] using hp
        rw [he,hb]
        exact evenTest_cons_true cap c d hc hd hcap (hodd ht)
    · intro hp
      cases hb : v 0
      · have ht : parity (Fin.tail v)=true := by simpa [parity,hb] using hp
        rw [he,hb]
        exact oddTest_cons_false (hodd ht)
      · have ht : parity (Fin.tail v)=false := by simpa [parity,hb] using hp
        rw [he,hb]
        exact oddTest_cons_true (heven ht)


 theorem mul_weighted_translation {m n : ℕ} (F : Matrix (Bits m) (Bits n) ℂ)
    (R : QMatrix n) (v : Bits n) (f : Bits n → ℂ)
    (he : ∀ y x, R y x=if y=translate v x then f x else 0) (y : Bits m) (x : Bits n) :
    (F*R) y x=F y (translate v x)*f x := by
  simp [Matrix.mul_apply,he]

 theorem projector_eq_half_reflection {n : ℕ} (P : QMatrix n) :
    P=(1/2 : ℂ) • (reflection P+1) := by
  ext x y
  simp [reflection,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- An odd translation would survive a completely explicit odd-cap test as a
coherent unary state. Hence every actual projector translation has even parity. -/
theorem physical_translation_even {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (P : Gadget (DaggerLibrary.library G) n n) (v : Bits n)
    (hv : WeightedTranslation (reflection P.matrix) v) : parity v=false := by
  by_contra hp
  have hodd : parity v=true := Bool.eq_true_of_not_eq_false hp
  obtain ⟨cup,c,d,hc,hd,hcd,hcup⟩ := exists_balanced_odd_cup hcoh hf hn
  let cap := DaggerLibrary.daggerGadget cup
  have hcap : ∀ y x, cap.matrix y x=odd (star c) (star d) x := by
    intro y x
    simp only [cap,DaggerLibrary.daggerGadget_matrix,Matrix.conjTranspose_apply,hcup]
    unfold odd
    split_ifs <;> simp
  obtain ⟨F,x,a,b,ha,hb,h0,h1⟩ :=
    (parity_tests cap (star c) (star d) (star_ne_zero.mpr hc) (star_ne_zero.mpr hd) hcap v).2 hodd
  obtain ⟨f,hfmod,he⟩ := hv
  have hfn : f x ≠ 0 := by
    intro hz
    have h := hfmod x
    rw [hz,Complex.normSq_zero] at h
    norm_num at h
  let S := GadgetComposition.compose (P.pinInput x) F
  have hs (y : Bits 1) : S.matrix y Fin.elim0=
      (1/2 : ℂ)*(F.matrix y (translate v x)*f x+F.matrix y x) := by
    have hs' : S.matrix y Fin.elim0=(F.matrix*P.matrix) y x := by
      simp only [S,GadgetComposition.compose_matrix,Matrix.mul_apply,Gadget.pinInput_matrix]
    rw [hs']
    conv_lhs => rw [projector_eq_half_reflection P.matrix]
    rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_apply,Matrix.add_apply,
      mul_weighted_translation F.matrix (reflection P.matrix) v f he]
    rfl
  apply DaggerLibrary.no_coherence hcoh
  refine ⟨S,?_,?_⟩
  · rw [hs,h0,h1]
    simp only [Bool.false_eq_true,ite_false,ite_true,zero_mul,zero_add]
    exact mul_ne_zero (by norm_num) ha
  · rw [hs,h0,h1]
    simp only [Bool.true_eq_false,ite_false,ite_true,add_zero]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hb hfn)

end AmplitudeNorm.ComputationalReflection
