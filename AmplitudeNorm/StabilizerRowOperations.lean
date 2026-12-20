import AmplitudeNorm.CliffordInitialTableau
import PlanarHom.BinaryDivisionMachine

/-! Exact phase-aware stabilizer row multiplication, with an actual polynomial
bit-time implementation. This is the elementary operation needed by elimination. -/
noncomputable section
namespace AmplitudeNorm.StabilizerRowOperations
open CliffordTableau PauliCentralizer PauliAlgebra
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives BinaryArithmetic
open MonomialMachineLists

def dotCount {n : ℕ} (a b : Bits n) : ℕ := ∑ i, if a i && b i then 1 else 0

def multiply {n : ℕ} (p q : Label n) : Label n :=
  (xorBits p.1 q.1, xorBits p.2.1 q.2.1,
    ⟨(p.2.2.val + q.2.2.val + 2 * dotCount p.2.1 q.1) % 4, Nat.mod_lt _ (by decide)⟩)

theorem sign_dotCount {n : ℕ} (a b : Bits n) : sign a b = Complex.I ^ (2 * dotCount a b) := by
  rw [pow_mul,Complex.I_sq]
  unfold sign dotCount
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  cases ha : a i <;> cases hb : b i <;> simp [ha,hb]

theorem multiply_matrix {n : ℕ} (p q : Label n) :
    matrix (multiply p q) = matrix p * matrix q := by
  simp only [matrix, multiply,pauli_eq_XZ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,XZ_mul]
  rw [sign_dotCount,← mul_assoc, mul_comm (Complex.I ^ q.2.2.val) (Complex.I ^ p.2.2.val),
    ← pow_add,← pow_add]
  exact congrArg (fun c : ℂ => c • (X (xorBits p.1 q.1) * Z (xorBits p.2.1 q.2.1)))
    (pow_eq_pow_mod _ I_four).symm

/-- Multiplying stabilizer rows preserves their literal fixed-state equations. -/
theorem multiply_stabilizes {n : ℕ} (p q : Label n) (v : Bits n → ℂ)
    (hp : (matrix p).mulVec v = v) (hq : (matrix q).mulVec v = v) :
    (matrix (multiply p q)).mulVec v = v := by
  rw [multiply_matrix,← Matrix.mulVec_mulVec,hq,hp]

def zipBits (f : Bool × Bool → Bool) (p : List Bool × List Bool) : List Bool :=
  p.1.zipIdx.map (fun a => f (a.1,lookup p.2 a.2 false))

theorem fp_zipBits (f : Bool × Bool → Bool) :
    FP (BitEncoding.bool.list.prod BitEncoding.bool.list) BitEncoding.bool.list (zipBits f) := by
  let ec := BitEncoding.bool.list
  let ea := BitEncoding.bool.prod BitEncoding.nat
  have hc := fp_fst ec ea
  have ha := fp_snd ec ea
  have hi := ha.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  have hb := ha.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have hv := (hc.pair hi).comp (fp_lookup BitEncoding.bool false)
  have hbody := (hb.pair hv).comp (fp_bool_gate f)
  have hs := fp_snd ec ec
  have hz := (fp_fst ec ec).comp (ListIndexMachines.fp_zipIdx BitEncoding.bool)
  exact (hs.pair hz).comp (ListContextMachines.fp_mapWithContext ec ea BitEncoding.bool
    (fun p => f (p.2.1,lookup p.1 p.2.2 false)) hbody)

theorem zipBits_ofFn {n : ℕ} (f : Bool × Bool → Bool) (a b : Bits n) :
    zipBits f (List.ofFn a,List.ofFn b) = List.ofFn (fun i => f (a i,b i)) := by
  apply List.ext_getElem
  · simp [zipBits]
  · intro i hi hj
    have hin : i < n := by simpa using hj
    simp [zipBits, lookup_ofFn b ⟨i,hin⟩]

def rawDotCount (p : List Bool × List Bool) : ℕ :=
  ((zipBits (fun p => p.1 && p.2) p).map (fun b => if b then 1 else 0)).sum

theorem fp_rawDotCount : FP (BitEncoding.bool.list.prod BitEncoding.bool.list)
    BitEncoding.nat rawDotCount :=
  ((fp_zipBits (fun p => p.1 && p.2)).comp (ListMapMachines.fp_map BitEncoding.bool BitEncoding.nat
    (fun b => if b then 1 else 0) (fp_bool_unary BitEncoding.nat _))).comp NatListSumMachines.fp_sum

theorem rawDotCount_ofFn {n : ℕ} (a b : Bits n) :
    rawDotCount (List.ofFn a,List.ofFn b) = dotCount a b := by
  simp [rawDotCount,zipBits_ofFn,List.map_ofFn,List.sum_ofFn,dotCount]

def rawMultiply (p : RawLabel × RawLabel) : RawLabel :=
  (zipBits (fun p => p.1 ^^ p.2) (p.1.1,p.2.1),
    zipBits (fun p => p.1 ^^ p.2) (p.1.2.1,p.2.2.1),
    (p.1.2.2 + p.2.2.2 + 2 * rawDotCount (p.1.2.1,p.2.1)) % 4)

/-- Phase-aware row addition is a genuine bit algorithm, including parity
calculation, indexed scans, integer addition, and remainder computation. -/
theorem fp_rawMultiply : FP (rawLabelEncoding.prod rawLabelEncoding) rawLabelEncoding rawMultiply := by
  let e := rawLabelEncoding.prod rawLabelEncoding
  have hp := fp_fst rawLabelEncoding rawLabelEncoding
  have hq := fp_snd rawLabelEncoding rawLabelEncoding
  have hx := fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat)
  have hr := fp_snd BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat)
  have hz := hr.comp (fp_fst BitEncoding.bool.list BitEncoding.nat)
  have hk := hr.comp (fp_snd BitEncoding.bool.list BitEncoding.nat)
  have ha := ((hp.comp hx).pair (hq.comp hx)).comp (fp_zipBits (fun p => p.1 ^^ p.2))
  have hb := ((hp.comp hz).pair (hq.comp hz)).comp (fp_zipBits (fun p => p.1 ^^ p.2))
  have hd := ((hp.comp hz).pair (hq.comp hx)).comp fp_rawDotCount
  have hdouble := (hd.pair hd).comp fp_addition
  have hph := ((hp.comp hk).pair (hq.comp hk)).comp fp_addition
  have hsum := (hph.pair hdouble).comp fp_addition
  have hmod := ((hsum.pair (fp_const e BitEncoding.nat 4)).comp fp_division).comp
    (fp_snd BitEncoding.nat BitEncoding.nat)
  exact (ha.pair (hb.pair hmod)).congr (fun p => by simp [Function.comp_def,rawMultiply,two_mul])

theorem rawMultiply_physical {n : ℕ} (p q : Label n) :
    rawMultiply (encodeLabel p,encodeLabel q) = encodeLabel (multiply p q) := by
  simp only [rawMultiply,encodeLabel,zipBits_ofFn,rawDotCount_ofFn,multiply]
  rfl

theorem rawMultiply_lengths (p : RawLabel × RawLabel) :
    (rawMultiply p).1.length = p.1.1.length ∧
    (rawMultiply p).2.1.length = p.1.2.1.length ∧ (rawMultiply p).2.2 < 4 := by
  exact ⟨by simp [rawMultiply,zipBits],by simp [rawMultiply,zipBits],Nat.mod_lt _ (by decide)⟩

end AmplitudeNorm.StabilizerRowOperations
