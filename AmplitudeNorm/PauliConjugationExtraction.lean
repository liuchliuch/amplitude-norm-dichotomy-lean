import AmplitudeNorm.PauliPlacementRestriction
import AmplitudeNorm.PauliGeneratorClosure
import AmplitudeNorm.ComputationalReflectionTranslation

/-! Exact cancellation of the Z and global-phase factors of a literal Pauli,
for extracting generator normalization from actual reflection products. -/
noncomputable section
namespace AmplitudeNorm.PauliConjugationExtraction
open PauliCentralizer PauliAlgebra CliffordStabilizers PauliGeneratorClosure
variable {n : ℕ}

theorem remove_phase (k : Fin 4) {P : QMatrix n}
    (h : IsPauli ((Complex.I ^ k.val) • P)) : IsPauli P := by
  have hh := phase_isPauli (4-k.val) h
  rw [smul_smul,← pow_add, Nat.sub_add_cancel (by omega),I_four,one_smul] at hh
  exact hh

theorem conjugate_X_of_pauli (W : QMatrix n) (hW : W.conjTranspose*W=1)
    (a b : Bits n) (k : Fin 4)
    (hT : IsPauli (W*pauliMatrix a b k*W.conjTranspose))
    (hZ : IsPauli (W*Z b*W.conjTranspose)) : IsPauli (W*X a*W.conjTranspose) := by
  have h := mul_isPauli hT hZ
  rw [← conjugate_mul W _ _ hW] at h
  have he : pauliMatrix a b k * Z b = (Complex.I ^ k.val) • X a := by
    rw [pauli_eq_XZ,Matrix.smul_mul,Matrix.mul_assoc,Z_mul_self,Matrix.mul_one]
  rw [he,Matrix.mul_smul,Matrix.smul_mul] at h
  exact remove_phase k h

theorem pauli_X_label {T : QMatrix n} (hT : IsPauli T) (a : Bits n)
    (hzero : ∀ y x, y ≠ xorBits a x → T y x=0) :
    ∃ b k, T=pauliMatrix a b k := by
  classical
  obtain ⟨c,b,k,he⟩ := hT
  have hc : c=a := by
    by_contra hn
    have h := hzero c (fun _=>false) (by simpa using hn)
    rw [he] at h
    have hnz : pauliMatrix c b k c (fun _=>false) ≠ 0 := by
      simpa [pauliMatrix] using pow_ne_zero k.val Complex.I_ne_zero
    exact hnz h
  exact ⟨b,k,hc ▸ he⟩

theorem conjugate_X_of_translation (W : QMatrix n) (hW : W.conjTranspose*W=1)
    (T : QMatrix n) (a : Bits n) (hT : IsPauli T)
    (hzero : ∀ y x, y ≠ xorBits a x → T y x=0)
    (himage : IsPauli (W*T*W.conjTranspose))
    (hZ : ∀b, IsPauli (W*Z b*W.conjTranspose)) : IsPauli (W*X a*W.conjTranspose) := by
  obtain ⟨b,k,rfl⟩ := pauli_X_label hT a hzero
  exact conjugate_X_of_pauli W hW a b k himage (hZ b)

theorem basisZ_eq (i : Fin n) : ComputationalReflection.basisZ i=Z (singleBit i) := by
  classical
  ext y x
  by_cases h : y=x
  · subst y
    simp only [ComputationalReflection.basisZ,Matrix.diagonal_apply,Z_apply,ite_true]
    change (if x i then (-1 : ℂ) else 1) = sign (fun j => decide (j=i)) x
    rw [sign_single]
  · simp [ComputationalReflection.basisZ,Matrix.diagonal_apply,Z_apply,h]

theorem frame_Z (D : DiagonalUnaryFrame) (b : Bits n) : D.conjugate (Z b)=Z b := by
  classical
  ext y x
  by_cases h : y=x
  · subst y
    simp only [DiagonalUnaryFrame.conjugate,Z_apply,ite_true]
    calc
      _ = (star (D.tensorEntry x)*D.tensorEntry x)*sign b x := by ring
      _ = sign b x := by rw [D.star_mul_tensorEntry,one_mul]
  · simp [DiagonalUnaryFrame.conjugate,Z_apply,h]

theorem frame_basisZ (D : DiagonalUnaryFrame) (i : Fin n) :
    D.conjugate (ComputationalReflection.basisZ i)=ComputationalReflection.basisZ i := by
  rw [basisZ_eq,frame_Z]

end AmplitudeNorm.PauliConjugationExtraction
