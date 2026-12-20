import AmplitudeNorm.CircuitUnitarity

namespace AmplitudeNorm
namespace CircuitTensor
open CircuitUnitarity

def embedGate {G : Library} {m n : ℕ} (e : Fin m ↪ Fin n)
    (p : PlacedGate G m) : PlacedGate G n := ⟨p.gate, p.wires.trans e⟩

def embed {G : Library} {m n : ℕ} (e : Fin m ↪ Fin n)
    (C : Circuit G m) : Circuit G n := C.map (embedGate e)

theorem outside_comp {k m n : ℕ} (e : Fin m ↪ Fin n) (p : Fin k ↪ Fin m)
    (y x : Bits n) : SameOutside (p.trans e) y x ↔
      SameOutside e y x ∧ SameOutside p (y ∘ e) (x ∘ e) := by
  constructor
  · intro h
    constructor
    · intro i hi
      apply h i
      rintro ⟨j, rfl⟩
      exact hi ⟨p j, rfl⟩
    · intro i hi
      apply h (e i)
      rintro ⟨j, hj⟩
      exact hi ⟨j, e.injective hj⟩
  · rintro ⟨h, k⟩ i hi
    by_cases he : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := he
      apply k j
      rintro ⟨a, rfl⟩
      exact hi ⟨a, rfl⟩
    · exact h i he

theorem lift_comp {k m n : ℕ} (e : Fin m ↪ Fin n) (p : Fin k ↪ Fin m)
    (U : QMatrix k) : liftMatrix e (liftMatrix p U) = liftMatrix (p.trans e) U := by
  classical
  ext y x
  simp only [liftMatrix, outside_comp]
  by_cases h : SameOutside e y x <;> by_cases k : SameOutside p (y ∘ e) (x ∘ e) <;>
    simp [h, Function.comp_def]

theorem embedGate_matrix {G : Library} {m n : ℕ} (e : Fin m ↪ Fin n)
    (p : PlacedGate G m) : (embedGate e p).matrix = liftMatrix e p.matrix := by
  rw [placed_eq_lift, placed_eq_lift, lift_comp]
  rfl

theorem embed_eval {G : Library} {m n : ℕ} (e : Fin m ↪ Fin n)
    (C : Circuit G m) : (embed e C).eval = liftMatrix e C.eval := by
  induction C with
  | nil => exact (lift_one e).symm
  | cons p ps ih =>
    change (embed e ps).eval * (embedGate e p).matrix = liftMatrix e (Circuit.eval ps * p.matrix)
    rw [ih, embedGate_matrix, lift_mul]

def left (n m : ℕ) : Fin n ↪ Fin (n+m) := ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩
def right (n m : ℕ) : Fin m ↪ Fin (n+m) := ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩
theorem left_right_disjoint (n m : ℕ) :
    Disjoint (Set.range (left n m)) (Set.range (right n m)) := by
  rw [Set.disjoint_left]
  rintro i ⟨j, rfl⟩ ⟨k, hk⟩
  have hv := congrArg Fin.val hk
  simp [left, right] at hv
  omega

def join {n m : ℕ} (x : Bits n) (y : Bits m) : Bits (n+m) := Fin.append x y

@[simp] theorem join_left {n m : ℕ} (x : Bits n) (y : Bits m) :
    join x y ∘ left n m = x := by funext i; simp [join, left]
@[simp] theorem join_right {n m : ℕ} (x : Bits n) (y : Bits m) :
    join x y ∘ right n m = y := by funext i; simp [join, right]

theorem bits_ext {n m : ℕ} {x y : Bits (n+m)}
    (hl : x ∘ left n m = y ∘ left n m)
    (hr : x ∘ right n m = y ∘ right n m) : x = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun hl j
  · exact congrFun hr j

@[simp] theorem join_split {n m : ℕ} (x : Bits (n+m)) :
    join (x ∘ left n m) (x ∘ right n m) = x := by
  apply bits_ext <;> simp

theorem outside_left {n m : ℕ} (x y : Bits (n+m)) :
    SameOutside (left n m) x y ↔ x ∘ right n m = y ∘ right n m := by
  constructor
  · intro h; funext i; apply h
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    simp [left, right] at hv
    omega
  · intro h i
    refine Fin.addCases (fun j hi => ?_) (fun j hi => ?_) i
    · exact False.elim (hi ⟨j, rfl⟩)
    · exact congrFun h j

theorem outside_right {n m : ℕ} (x y : Bits (n+m)) :
    SameOutside (right n m) x y ↔ x ∘ left n m = y ∘ left n m := by
  constructor
  · intro h; funext i; apply h
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    simp [left, right] at hv
    omega
  · intro h i
    refine Fin.addCases (fun j hi => ?_) (fun j hi => ?_) i
    · exact congrFun h j
    · exact False.elim (hi ⟨j, rfl⟩)

theorem lift_parallel_entry {n m : ℕ} (U : QMatrix n) (V : QMatrix m)
    (x y : Bits n) (a b : Bits m) :
    (liftMatrix (right n m) V * liftMatrix (left n m) U) (join y b) (join x a) =
      U y x * V b a := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (join y a)]
  · simp [liftMatrix, outside_left, outside_right, mul_comm]
  · intro z hz hne
    by_cases hl : z ∘ left n m = y
    · by_cases hr : z ∘ right n m = a
      · have he : z = join y a := by
          apply bits_ext <;> simp [hl, hr]
        exact False.elim (hne he)
      · simp [liftMatrix, outside_left, outside_right, hr]
    · have hly : y ≠ z ∘ left n m := Ne.symm hl
      simp [liftMatrix, outside_left, outside_right, hly]
  · simp

/-- Actual execution on disjoint blocks, with no new gate types. -/
def parallel {G : Library} {n m : ℕ} (C : Circuit G n) (D : Circuit G m) :
    Circuit G (n+m) := embed (left n m) C ++ embed (right n m) D

theorem parallel_amplitude {G : Library} {n m : ℕ} (C : Circuit G n) (D : Circuit G m)
    (x y : Bits n) (a b : Bits m) :
    (parallel C D).amplitude (join x a) (join y b) = C.amplitude x y * D.amplitude a b := by
  unfold Circuit.amplitude parallel
  rw [Circuit.eval_append, embed_eval, embed_eval, lift_parallel_entry]

@[simp] theorem embed_length {G : Library} {m n : ℕ} (e : Fin m ↪ Fin n)
    (C : Circuit G m) : (embed e C).length = C.length := List.length_map _

@[simp] theorem parallel_length {G : Library} {n m : ℕ} (C : Circuit G n) (D : Circuit G m) :
    (parallel C D).length = C.length + D.length := by simp [parallel]

/-- Recursive width keeps the literal list construction free of transport casts. -/
def powerWidth (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => powerWidth n t + n

@[simp] theorem powerWidth_eq (n t : ℕ) : powerWidth n t = t*n := by
  induction t with
  | zero => simp [powerWidth]
  | succ t ih => simp [powerWidth, ih, Nat.succ_mul]

/-- A tensor power is a list of original library gates on disjoint blocks. -/
def power {G : Library} {n : ℕ} (C : Circuit G n) : (t : ℕ) → Circuit G (powerWidth n t)
  | 0 => []
  | t+1 => parallel (power C t) C

def powerBits {n : ℕ} (x : Bits n) : (t : ℕ) → Bits (powerWidth n t)
  | 0 => Fin.elim0
  | t+1 => join (powerBits x t) x

theorem power_amplitude {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (t : ℕ) :
    (power C t).amplitude (powerBits x t) (powerBits y t) = (C.amplitude x y)^t := by
  induction t with
  | zero =>
    change Circuit.amplitude ([] : Circuit G 0) Fin.elim0 Fin.elim0 = _
    rw [Circuit.amplitude_nil]
    simp
  | succ t ih =>
    change (parallel (power C t) C).amplitude
      (join (powerBits x t) x) (join (powerBits y t) y) = _
    rw [parallel_amplitude, ih, pow_succ]

@[simp] theorem power_length {G : Library} {n : ℕ} (C : Circuit G n) (t : ℕ) :
    (power C t).length = t * C.length := by
  induction t with
  | zero => simp [powerWidth, power]
  | succ t ih =>
    change (parallel (power C t) C).length = _
    rw [parallel_length, ih, Nat.succ_mul]

theorem power_amplitude_ne_zero {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (h : C.amplitude x y ≠ 0) (t : ℕ) :
    (power C t).amplitude (powerBits x t) (powerBits y t) ≠ 0 := by
  rw [power_amplitude]
  exact pow_ne_zero t h

end CircuitTensor
end AmplitudeNorm
