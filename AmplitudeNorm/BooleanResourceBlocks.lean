import AmplitudeNorm.ResourcePrimitives
import AmplitudeNorm.DualRailExtraction

/-! Constant-size, open directed primitive networks for the literal Boolean
reference library. Primitive leaves are targets, not extra physical gates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.BooleanResourceBlocks
open BooleanResources ResourcePrimitives CircuitTensor GadgetTensor

/-- Literal interleaved dual-rail encoding at every arity. -/
def code {n : ℕ} (x : Bits n) : Bits (2*n) := fun i =>
  if i.val % 2 = 0 then x ⟨i.val / 2, by omega⟩ else !x ⟨i.val / 2, by omega⟩

def even (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨2*i.val, by omega⟩
def decode {n : ℕ} (x : Bits (2*n)) : Bits n := fun i => x (even n i)

@[simp] theorem decode_code {n : ℕ} (x : Bits n) : decode (code x) = x := by
  funext i
  simp [decode,code,even]

theorem code_injective {n : ℕ} : Function.Injective (@code n) := by
  intro x y h
  simpa using congrArg decode h

def valid {n : ℕ} (x : Bits (2*n)) : Prop := x = code (decode x)

theorem valid_iff_range {n : ℕ} (x : Bits (2*n)) : valid x ↔ x ∈ Set.range (@code n) := by
  constructor
  · intro h; exact ⟨decode x,h.symm⟩
  · rintro ⟨a,rfl⟩; simp [valid]

def embedding (n : ℕ) : Matrix (Bits (2*n)) (Bits n) ℂ := functionMatrix code

def encoded {m n : ℕ} (M : Matrix (Bits n) (Bits m) ℂ) :
    Matrix (Bits (2*n)) (Bits (2*m)) ℂ := embedding n * M * (embedding m).conjTranspose

def filteredMatrix {α β : Type*} (f : α → β) (p : α → Prop) : Matrix β α ℂ :=
  by classical exact fun y x => if y = f x ∧ p x then 1 else 0

theorem filteredMatrix_comp {α β γ : Type*} [Fintype β]
    (f : α → β) (p : α → Prop) (g : β → γ) (q : β → Prop) :
    filteredMatrix g q * filteredMatrix f p = filteredMatrix (g ∘ f) (fun x => p x ∧ q (f x)) := by
  classical
  ext y x
  simp only [Matrix.mul_apply, filteredMatrix, ite_and, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases hp : p x <;> by_cases hq : q (f x) <;> by_cases hy : y = g (f x) <;>
    simp [hp,hq,hy]

theorem filteredMatrix_identity (n : ℕ) : filteredMatrix (id : Bits n → Bits n) (fun _ => True) = 1 := by
  classical
  ext y x
  simp [filteredMatrix,Matrix.one_apply]

theorem filteredMatrix_tensor {m n p q : ℕ} (f : Bits m → Bits n) (hf : Bits m → Prop)
    (g : Bits p → Bits q) (hg : Bits p → Prop) :
    matrixTensor (filteredMatrix f hf) (filteredMatrix g hg) =
      filteredMatrix (fun x => join (f (x ∘ left m p)) (g (x ∘ right m p)))
        (fun x => hf (x ∘ left m p) ∧ hg (x ∘ right m p)) := by
  classical
  ext y x
  have he : y = join (f (x ∘ left m p)) (g (x ∘ right m p)) ↔
      y ∘ left n q = f (x ∘ left m p) ∧ y ∘ right n q = g (x ∘ right m p) := by
    constructor
    · intro h; simp [h]
    · rintro ⟨h₁,h₂⟩; rw [← join_split y,h₁,h₂]
  simp only [matrixTensor,filteredMatrix,he]
  by_cases h₁ : y ∘ left n q = f (x ∘ left m p) <;>
    by_cases h₂ : y ∘ right n q = g (x ∘ right m p) <;>
    by_cases h₃ : hf (x ∘ left m p) <;> by_cases h₄ : hg (x ∘ right m p) <;>
    simp [h₁,h₂,h₃,h₄]

theorem encoded_function {m n : ℕ} (f : Bits m → Bits n) :
    encoded (functionMatrix f) = filteredMatrix (fun x => code (f (decode x))) valid := by
  classical
  unfold encoded embedding
  rw [functionMatrix_comp]
  ext y x
  by_cases hx : valid x
  · have he : x = code (decode x) := hx
    rw [he]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,functionMatrix,
      filteredMatrix,code_injective.eq_iff,valid]
  · have hn (a : Bits m) : x ≠ code a := by
      intro he; exact hx ((valid_iff_range x).mpr ⟨a,he.symm⟩)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,functionMatrix,filteredMatrix,hx,hn]

theorem primitive_inputCode (s : DualRailResource.Shape) :
    DualRailResource.inputCode s = @code s.inputs := by
  cases s <;> funext x i <;> fin_cases i <;> rfl

theorem primitive_outputCode (s : DualRailResource.Shape) :
    DualRailResource.outputCode s = @code s.outputs := by
  cases s <;> funext x i <;> fin_cases i <;> rfl

theorem primitive_encoded (P : Primitive) :
    DualRailResource.encoded (shape P) (ResourcePrimitives.matrix P) =
      encoded (ResourcePrimitives.matrix P) := by
  rw [DualRailResource.encoded_eq]
  have hi : DualRailResource.inputEmbedding (shape P) = embedding (shape P).inputs := by
    ext x a
    simp only [DualRailResource.inputEmbedding,embedding,functionMatrix,primitive_inputCode]
    split_ifs <;> rfl
  have ho : DualRailResource.outputEmbedding (shape P) = embedding (shape P).outputs := by
    ext x a
    simp only [DualRailResource.outputEmbedding,embedding,functionMatrix,primitive_outputCode]
    split_ifs <;> rfl
  rw [hi,ho]
  rfl

theorem filteredMatrix_rewire {m n a b : ℕ} (f : Bits m → Bits n) (p : Bits m → Prop)
    (i : Fin m ≃ Fin a) (o : Fin n ≃ Fin b) :
    (fun y x => filteredMatrix f p (y ∘ o) (x ∘ i)) =
      filteredMatrix (fun x => f (x ∘ i) ∘ o.symm) (fun x => p (x ∘ i)) := by
  classical
  ext y x
  have he : y ∘ o = f (x ∘ i) ↔ y = f (x ∘ i) ∘ o.symm := by
    constructor
    · intro h; funext k; simpa using congrFun h (o.symm k)
    · intro h; funext k; simp [h]
  simp only [filteredMatrix,he]
  split_ifs <;> rfl

/-- No feedback, trace, fanout, or sum constructor is available. -/
inductive Block : ℕ → ℕ → Type where
  | primitive (P : Primitive) : Block (2*(shape P).inputs) (2*(shape P).outputs)
  | identity (n : ℕ) : Block n n
  | tensor {m n p q : ℕ} (A : Block m n) (B : Block p q) : Block (m+p) (n+q)
  | compose {m n p : ℕ} (A : Block m n) (B : Block n p) : Block m p
  | rewire {m n a b : ℕ} (A : Block m n) (input : Fin m ≃ Fin a)
      (output : Fin n ≃ Fin b) : Block a b

def Block.semantics {m n : ℕ} : Block m n → Matrix (Bits n) (Bits m) ℂ
  | .primitive P => DualRailResource.encoded (shape P) (ResourcePrimitives.matrix P)
  | .identity _ => 1
  | .tensor A B => matrixTensor A.semantics B.semantics
  | .compose A B => B.semantics * A.semantics
  | .rewire A i o => fun y x => A.semantics (y ∘ o) (x ∘ i)

def Block.instantiate {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    {m n : ℕ} : Block m n → Gadget G m n
  | .primitive P => T P
  | .identity n => GadgetNetwork.identity G n
  | .tensor A B => GadgetTensor.tensor (A.instantiate T) (B.instantiate T)
  | .compose A B => GadgetComposition.compose (A.instantiate T) (B.instantiate T)
  | .rewire A i o => LiveWireNetwork.rewire (A.instantiate T) i o

def Block.leaves {m n : ℕ} : Block m n → ℕ
  | .primitive _ => 1
  | .identity _ => 0
  | .tensor A B => A.leaves+B.leaves
  | .compose A B => A.leaves+B.leaves
  | .rewire A _ _ => A.leaves

def Block.depth {m n : ℕ} : Block m n → ℕ
  | .primitive _ => 1
  | .identity _ => 0
  | .tensor A B => max A.depth B.depth
  | .compose A B => A.depth+B.depth
  | .rewire A _ _ => A.depth

def Block.width {m n : ℕ} : Block m n → ℕ
  | .primitive P => max (2*(shape P).inputs) (2*(shape P).outputs)
  | .identity n => n
  | .tensor A B => A.width+B.width
  | .compose A B => max A.width B.width
  | .rewire A _ _ => A.width

/-- Instantiation has exact ordinary matrix semantics on every physical input. -/
theorem Block.instantiate_semantics {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (hT : ∀ P, (T P).matrix = DualRailResource.encoded (shape P) (ResourcePrimitives.matrix P))
    {m n : ℕ} (A : Block m n) : (A.instantiate T).matrix = A.semantics := by
  induction A with
  | primitive P => exact hT P
  | identity n => exact GadgetNetwork.identity_matrix G n
  | tensor A B hA hB => rw [Block.instantiate,tensor_matrix,hA,hB]; rfl
  | compose A B hA hB => rw [Block.instantiate,GadgetComposition.compose_matrix,hA,hB]; rfl
  | rewire A i o hA => ext y x; rw [Block.instantiate,LiveWireNetwork.rewire_matrix,hA]; rfl

def cnotBlock : Block 4 4 :=
  .compose (.tensor (.primitive .copy) (.identity 2))
    (.tensor (.identity 2) (.primitive .xorGate))

def controlOrder : Equiv.Perm (Fin 10) where
  toFun := ![0,1,4,5,2,3,6,7,8,9]
  invFun := ![0,1,4,5,2,3,6,7,8,9]
  left_inv := by decide
  right_inv := by decide

def toffoliBlock : Block 6 6 :=
  .compose
    (.rewire (.tensor (.tensor (.primitive .copy) (.primitive .copy)) (.identity 2))
      (Equiv.refl _) controlOrder)
    (.compose (.tensor (.identity 4) (.tensor (.primitive .andGate) (.identity 2)))
      (.tensor (.identity 4) (.primitive .xorGate)))


 theorem cnotBlock_semantics : cnotBlock.semantics =
    encoded (functionMatrix CountingReferenceGates.bitCNOT) := by
  simp only [cnotBlock,Block.semantics]
  rw [primitive_encoded,primitive_encoded]
  change matrixTensor (1 : QMatrix 2) (encoded (functionMatrix xorBits)) *
    matrixTensor (encoded (functionMatrix copyBits)) (1 : QMatrix 2) = _
  rw [encoded_function,encoded_function,← filteredMatrix_identity 2,
    filteredMatrix_tensor,filteredMatrix_tensor,filteredMatrix_comp,encoded_function]
  congr 1
  · funext x i
    fin_cases i <;>
      simp [Function.comp_def,join,Fin.append,left,right,Fin.addCases,code,decode,even,
        copyBits,xorBits,CountingReferenceGates.bitCNOT]
  · funext x
    apply propext
    simp [valid,Function.comp_def,join,Fin.append,left,right,Fin.addCases,code,decode,even,
      copyBits,funext_iff,Fin.forall_fin_succ]

 theorem toffoliBlock_semantics : toffoliBlock.semantics =
    encoded (functionMatrix CountingReferenceGates.bitToffoli) := by
  simp only [toffoliBlock,Block.semantics]
  simp only [primitive_encoded]
  change matrixTensor (1 : QMatrix 4) (encoded (functionMatrix xorBits)) *
    matrixTensor (1 : QMatrix 4) (matrixTensor (encoded (functionMatrix andBits)) (1 : QMatrix 2)) *
      (show Matrix (Bits 10) (Bits 6) ℂ from fun y x => matrixTensor (matrixTensor (encoded (functionMatrix copyBits))
        (encoded (functionMatrix copyBits))) (1 : QMatrix 2)
          (y ∘ controlOrder) (x ∘ Equiv.refl _)) = _
  simp only [encoded_function,← filteredMatrix_identity 2,← filteredMatrix_identity 4,
    filteredMatrix_tensor,filteredMatrix_rewire,filteredMatrix_comp]
  congr 1
  · funext x i
    fin_cases i <;>
      simp [Function.comp_def,join,Fin.append,left,right,Fin.addCases,code,decode,even,
        copyBits,andBits,xorBits,controlOrder,CountingReferenceGates.bitToffoli]
  · funext x
    apply propext
    simp [valid,Function.comp_def,join,Fin.append,left,right,Fin.addCases,code,decode,even,
      copyBits,andBits,controlOrder,funext_iff,Fin.forall_fin_succ,and_assoc]


/-- The five literal reference gates, with no semantic input assumption. -/
def block (g : Fin 5) : Block (2*CountingReferenceGates.arity g) (2*CountingReferenceGates.arity g) :=
  Fin.cases (.primitive .hadamard) (Fin.cases toffoliBlock
    (Fin.cases (.primitive .bitFlip) (Fin.cases cnotBlock
      (Fin.cases (.primitive .phase) (fun i => Fin.elim0 i))))) g

/-- Full-space equality, including every noncode input column and output row. -/
theorem block_semantics (g : Fin 5) :
    (block g).semantics = encoded (CountingReferenceGates.library.matrix g) := by
  fin_cases g
  · exact primitive_encoded .hadamard
  · exact toffoliBlock_semantics
  · exact primitive_encoded .bitFlip
  · exact cnotBlock_semantics
  · exact primitive_encoded .phase

theorem block_leaves (g : Fin 5) : (block g).leaves ≤ 4 := by
  fin_cases g <;> decide

theorem block_depth (g : Fin 5) : (block g).depth ≤ 3 := by
  fin_cases g <;> decide

theorem block_width (g : Fin 5) : (block g).width ≤ 10 := by
  fin_cases g <;> decide

/-- Primitive occurrences, including repeated COPY leaves, are counted literally. -/
def Block.primitives {m n : ℕ} : Block m n → List Primitive
  | .primitive P => [P]
  | .identity _ => []
  | .tensor A B => A.primitives ++ B.primitives
  | .compose A B => A.primitives ++ B.primitives
  | .rewire A _ _ => A.primitives

@[simp] theorem Block.primitives_length {m n : ℕ} (A : Block m n) :
    A.primitives.length = A.leaves := by
  induction A <;> simp_all [primitives,leaves]

/-- Fresh identity-wire blocks charged by literal physical compilation. -/
def Block.bypassCost {m n : ℕ} : Block m n → ℕ
  | .primitive _ => 0
  | .identity n => n
  | .tensor A B => A.bypassCost+B.bypassCost
  | .compose A B => A.bypassCost+B.bypassCost
  | .rewire A _ _ => A.bypassCost

theorem block_bypassCost (g : Fin 5) : (block g).bypassCost ≤ 12 := by
  fin_cases g <;> decide

theorem Block.instantiate_width {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    {m n : ℕ} (A : Block m n) :
    (A.instantiate T).width =
      (A.primitives.map (fun P => (T P).width)).sum + A.bypassCost := by
  induction A with
  | primitive P => simp [instantiate,primitives,bypassCost]
  | identity n => simp [instantiate,primitives,bypassCost,GadgetNetwork.identity]
  | tensor A B hA hB =>
    simp [instantiate,primitives,bypassCost,hA,hB,List.sum_append]; omega
  | compose A B hA hB =>
    simp [instantiate,primitives,bypassCost,hA,hB,List.sum_append]; omega
  | rewire A i o hA => exact hA

theorem Block.instantiate_length {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    {m n : ℕ} (A : Block m n) :
    (A.instantiate T).circuit.length =
      (A.primitives.map (fun P => (T P).circuit.length)).sum := by
  induction A with
  | primitive P => simp [instantiate,primitives]
  | identity n => simp [instantiate,primitives,GadgetNetwork.identity]
  | tensor A B hA hB =>
    rw [instantiate,GadgetTensor.tensor_length,hA,hB]
    simp [primitives,List.sum_append]
  | compose A B hA hB =>
    rw [instantiate,GadgetComposition.compose_length,hA,hB]
    simp [primitives,List.sum_append]
  | rewire A i o hA => exact hA

theorem block_physical_width_le {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (W : ℕ) (hW : ∀ P, (T P).width ≤ W) (g : Fin 5) :
    ((block g).instantiate T).width ≤ 4*W+12 := by
  rw [Block.instantiate_width]
  have hs : ((block g).primitives.map (fun P => (T P).width)).sum ≤ (block g).leaves*W := by
    rw [← Block.primitives_length]
    induction (block g).primitives with
    | nil => simp
    | cons P Ps ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; nlinarith [hW P]
  have hl := block_leaves g
  have hb := block_bypassCost g
  nlinarith

theorem block_physical_length_le {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (L : ℕ) (hL : ∀ P, (T P).circuit.length ≤ L) (g : Fin 5) :
    ((block g).instantiate T).circuit.length ≤ 4*L := by
  rw [Block.instantiate_length]
  have hs : ((block g).primitives.map (fun P => (T P).circuit.length)).sum ≤ (block g).leaves*L := by
    rw [← Block.primitives_length]
    induction (block g).primitives with
    | nil => simp
    | cons P Ps ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; nlinarith [hL P]
  exact hs.trans (Nat.mul_le_mul_right L (block_leaves g))

/-- Arbitrary complex physical input vectors, with no code-space promise. -/
theorem block_full_input (g : Fin 5) (v : Bits (2*CountingReferenceGates.arity g) → ℂ) :
    (block g).semantics.mulVec v =
      (embedding (CountingReferenceGates.arity g) * CountingReferenceGates.library.matrix g *
        (embedding (CountingReferenceGates.arity g)).conjTranspose).mulVec v := by
  rw [block_semantics]
  rfl

end AmplitudeNorm.BooleanResourceBlocks
