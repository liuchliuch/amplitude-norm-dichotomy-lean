import AmplitudeNorm.CompactRecoveryChoiCoordinates

/-! Unitary stabilizer Choi vectors force Clifford normalization. The input
Pauli labels are proved bijective by exact stabilizer cardinality and the
invertible Choi action; neither a Pauli dimension axiom nor a Clifford-orbit
characterization is used. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer PauliCentralizer PauliAlgebra CliffordStabilizers
open CircuitTensor GadgetTensor PauliGeneratorClosure
variable {n : ℕ}

structure ChoiPauliSplit (P : QMatrix (n+n)) where
  output : QMatrix n
  inputX : Bits n
  inputZ : Bits n
  output_pauli : IsPauli output
  matrix_eq : P = matrixTensor output (pauliMatrix inputX inputZ 0)

theorem pauli_has_choi_split (P : QMatrix (n+n)) (hP : IsPauli P) :
    Nonempty (ChoiPauliSplit P) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  exact ⟨{
    output := pauliMatrix (a ∘ left n n) (b ∘ left n n) k
    inputX := a ∘ right n n
    inputZ := b ∘ right n n
    output_pauli := ⟨_,_,_,rfl⟩
    matrix_eq := pauli_tensor_split a b k }⟩

def chooseChoiSplit (P : QMatrix (n+n)) (hP : IsPauli P) : ChoiPauliSplit P :=
  Classical.choice (pauli_has_choi_split P hP)

theorem ChoiPauliSplit.output_eq_conjugate {P : QMatrix (n+n)} (D : ChoiPauliSplit P)
    (U : QMatrix n) (hUr : U*U.conjTranspose = 1)
    (hfix : P.mulVec (choiVector U) = choiVector U) :
    D.output = U * pauliMatrix D.inputX D.inputZ 0 * U.conjTranspose := by
  rw [D.matrix_eq] at hfix
  exact choi_extract_conjugate U D.output D.inputX D.inputZ hUr hfix

/-- Every canonical input Pauli occurs in the stabilizer, and hence its
conjugate by U is a literal output Pauli. -/
theorem choi_group_canonical_conjugates (U : QMatrix n) (hUr : U*U.conjTranspose = 1)
    (S : SignedGroup (n+n)) (hS : S.carrier.card = 2^(n+n))
    (hfix : ∀ P ∈ S.carrier, P.mulVec (choiVector U) = choiVector U) :
    ∀ a b : Bits n, IsPauli (U * pauliMatrix a b 0 * U.conjTranspose) := by
  classical
  let D (P : ↥S.carrier) := chooseChoiSplit P.val (S.pauli P.val P.property)
  let f : ↥S.carrier → Bits n × Bits n := fun P => ((D P).inputX, (D P).inputZ)
  have hinj : Function.Injective f := by
    intro P Q hpq
    have ha : (D P).inputX = (D Q).inputX := congrArg Prod.fst hpq
    have hb : (D P).inputZ = (D Q).inputZ := congrArg Prod.snd hpq
    have hP := (D P).output_eq_conjugate U hUr (hfix P.val P.property)
    have hQ := (D Q).output_eq_conjugate U hUr (hfix Q.val Q.property)
    apply Subtype.ext
    rw [(D P).matrix_eq, (D Q).matrix_eq, hP, hQ, ha, hb]
  have hcard : Fintype.card ↥S.carrier = Fintype.card (Bits n × Bits n) := by
    simp [hS, Bits, pow_add]
  have hsur : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hcard⟩).2
  intro a b
  obtain ⟨P,hP⟩ := hsur (a,b)
  have ha : (D P).inputX = a := congrArg Prod.fst hP
  have hb : (D P).inputZ = b := congrArg Prod.snd hP
  have he := (D P).output_eq_conjugate U hUr (hfix P.val P.property)
  rw [ha,hb] at he
  rw [← he]
  exact (D P).output_pauli

/-- The full stabilizer-Choi-to-Clifford direction, up to an arbitrary
nonzero global normalization scalar. No actual cup is postulated here. -/
theorem clifford_of_stabilizer_choi (U : QMatrix n)
    (hUl : U.conjTranspose*U = 1) (hUr : U*U.conjTranspose = 1)
    (c : ℂ) (hc : c ≠ 0) (hJ : IsStabilizerState (c • choiVector U)) :
    IsClifford U := by
  obtain ⟨hn,S,hS,hfix⟩ := hJ
  have hfix' : ∀ P ∈ S.carrier, P.mulVec (choiVector U) = choiVector U := by
    intro P hP
    have he := hfix P hP
    rw [Matrix.mulVec_smul] at he
    funext x
    apply mul_left_cancel₀ hc
    exact congrFun he x
  have hcanonical := choi_group_canonical_conjugates U hUr S hS hfix'
  have hforward : ∀ P, IsPauli P → IsPauli (U*P*U.conjTranspose) := by
    intro P hP
    obtain ⟨a,b,k,rfl⟩ := hP
    have hh : IsPauli (U*(X a * Z b)*U.conjTranspose) := by
      simpa only [pauli_eq_XZ, Fin.val_zero, pow_zero, one_smul] using hcanonical a b
    rw [pauli_eq_XZ, Matrix.mul_smul, Matrix.smul_mul]
    exact phase_isPauli k.val hh
  exact ⟨hforward, reverse_of_forward U hUl hforward⟩

end AmplitudeNorm.CompactRecovery
