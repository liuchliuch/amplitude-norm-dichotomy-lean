import PlanarHom.ListIndexMachines
import PlanarHom.ListPredicateMachines
import PlanarHom.NatListSumMachines
import PlanarHom.ConditionalMachines

/-! Dynamic indexed reads and writes compiled from genuine framed-list TM2
machines. All list scans have their actual materialized-list costs. -/
namespace AmplitudeNorm.MonomialMachineLists
open PlanarHom PlanarHom.Complexity
open PairProjectionMachines ArithmeticCircuitPrimitives

variable {α : Type}

def lookupStep (s : ℕ × α) (a : α × ℕ) : ℕ × α :=
  if s.1 = a.2 then (s.1, a.1) else s

def lookup (xs : List α) (k : ℕ) (d : α) : α :=
  ((xs.zipIdx).foldl lookupStep (k,d)).2

theorem lookupStep_fst (s : ℕ × α) (a : α × ℕ) :
    (lookupStep s a).1 = s.1 := by simp [lookupStep]; split_ifs <;> rfl

theorem fold_lookupStep_fst (xs : List (α × ℕ)) (s : ℕ × α) :
    (xs.foldl lookupStep s).1 = s.1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons, ih, lookupStep_fst]

theorem fold_lookupStep_choice (xs : List (α × ℕ)) (s : ℕ × α) :
    (xs.foldl lookupStep s).2 = s.2 ∨
      ∃ a ∈ xs, (xs.foldl lookupStep s).2 = a.1 := by
  induction xs generalizing s with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rcases ih (lookupStep s a) with h | ⟨b,hb,h⟩
    · by_cases he : s.1 = a.2
      · exact Or.inr ⟨a, by simp, h.trans (by simp [lookupStep,he])⟩
      · exact Or.inl (h.trans (by simp [lookupStep,he]))
    · exact Or.inr ⟨b, by simp [hb], h⟩

theorem fp_lookupStep (e : BitEncoding α) :
    FP ((BitEncoding.nat.prod e).prod (e.prod BitEncoding.nat))
      (BitEncoding.nat.prod e) (fun p => lookupStep p.1 p.2) := by
  have hs := fp_fst (BitEncoding.nat.prod e) (e.prod BitEncoding.nat)
  have ha := fp_snd (BitEncoding.nat.prod e) (e.prod BitEncoding.nat)
  have hk := hs.comp (fp_fst BitEncoding.nat e)
  have hi := ha.comp (fp_snd e BitEncoding.nat)
  have hv := ha.comp (fp_fst e BitEncoding.nat)
  exact ((hk.pair hi).comp NatListSumMachines.fp_equal).ite (hk.pair hv) hs

private theorem lookup_prefix_bound (e : BitEncoding α) (s : ℕ × α)
    (xs : List (α × ℕ)) (i : ℕ) :
    ((BitEncoding.nat.prod e).encode ((xs.take i).foldl lookupStep s)).length ≤
      (Polynomial.C 4 * Polynomial.X + 1).eval
        (((BitEncoding.nat.prod e).prod (e.prod BitEncoding.nat).list).encode (s,xs)).length := by
  let N := (((BitEncoding.nat.prod e).prod (e.prod BitEncoding.nat).list).encode (s,xs)).length
  have hN : N = 2 * ((BitEncoding.nat.prod e).encode s).length +
      ((e.prod BitEncoding.nat).list.encode xs).length + 1 := BitEncoding.prod_length _ _ _
  have hs : ((BitEncoding.nat.prod e).encode s).length ≤ N := by omega
  have hl : ((e.prod BitEncoding.nat).list.encode xs).length ≤ N := by omega
  have hk : (BitEncoding.nat.encode s.1).length ≤ N := by
    rw [BitEncoding.prod_length] at hs; omega
  have hv : (e.encode ((xs.take i).foldl lookupStep s).2).length ≤ N := by
    rcases fold_lookupStep_choice (xs.take i) s with h | ⟨a,ha,h⟩
    · rw [h]; rw [BitEncoding.prod_length] at hs; omega
    · rw [h]
      have hm := ListMapMachines.mem_le_sum_map
        (fun a => ((e.prod BitEncoding.nat).encode a).length) (List.mem_of_mem_take ha)
      have hp := ListFlattenMachines.payloadSize_le_word (e.prod BitEncoding.nat) xs
      rw [ListFlattenMachines.payloadSize_eq] at hp
      rw [BitEncoding.prod_length] at hm
      omega
  rw [BitEncoding.prod_length, fold_lookupStep_fst]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_one]
  change _ ≤ 4*N+1
  omega

theorem fp_lookup (e : BitEncoding α) (d : α) :
    FP (e.list.prod BitEncoding.nat) e (fun p => lookup p.1 p.2 d) := by
  have hfold := ListFoldMachines.fp_foldl (e.prod BitEncoding.nat)
    (BitEncoding.nat.prod e) lookupStep (fp_lookupStep e)
    (Polynomial.C 4 * Polynomial.X + 1) (fun s xs i _ => lookup_prefix_bound e s xs i)
  have hx := fp_fst e.list BitEncoding.nat
  have hk := fp_snd e.list BitEncoding.nat
  have hstart := hk.pair (fp_const (e.list.prod BitEncoding.nat) e d)
  exact (((hstart.pair (hx.comp (ListIndexMachines.fp_zipIdx e))).comp hfold).comp
    (fp_snd BitEncoding.nat e)).congr (fun _ => rfl)

/-- Updating one physical bit scans the materialized vector; it does not
construct the exponentially larger set of all physical basis vectors. -/
def write (xs : List Bool) (k : ℕ) (b : Bool) : List Bool :=
  xs.zipIdx.map (fun p => if p.2 = k then b else p.1)

theorem fp_write :
    FP (BitEncoding.bool.list.prod (BitEncoding.nat.prod BitEncoding.bool))
      BitEncoding.bool.list (fun p => write p.1 p.2.1 p.2.2) := by
  let ec := BitEncoding.nat.prod BitEncoding.bool
  let ei := BitEncoding.bool.prod BitEncoding.nat
  have hc := fp_fst ec ei
  have hi := fp_snd ec ei
  have hk := hc.comp (fp_fst BitEncoding.nat BitEncoding.bool)
  have hb := hc.comp (fp_snd BitEncoding.nat BitEncoding.bool)
  have hj := hi.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  have hx := hi.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have htest := (hj.pair hk).comp NatListSumMachines.fp_equal
  have hbody := htest.ite hb hx
  have hm := ListContextMachines.fp_mapWithContext ec ei BitEncoding.bool
    (fun p => if p.2.2 = p.1.1 then p.1.2 else p.2.1) hbody
  have hs := fp_snd BitEncoding.bool.list ec
  have hz := (fp_fst BitEncoding.bool.list ec).comp (ListIndexMachines.fp_zipIdx BitEncoding.bool)
  exact (hs.pair hz).comp hm

@[simp] theorem write_length (xs : List Bool) (k : ℕ) (b : Bool) :
    (write xs k b).length = xs.length := by simp [write]

theorem fold_lookupStep_preserve (xs : List (α × ℕ)) (k : ℕ) (a : α)
    (h : ∀ b ∈ xs, b.2 = k → b.1 = a) :
    xs.foldl lookupStep (k,a) = (k,a) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb : lookupStep (k,a) b = (k,a) := by
      by_cases he : k = b.2
      · simp [lookupStep,he,h b (by simp) he.symm]
      · simp [lookupStep,he]
    rw [List.foldl_cons,hb]
    exact ih (fun c hc => h c (by simp [hc]))

theorem fold_lookupStep_of_mem (xs : List (α × ℕ)) (k : ℕ) (d a : α)
    (ha : (a,k) ∈ xs) (h : ∀ b ∈ xs, b.2 = k → b.1 = a) :
    xs.foldl lookupStep (k,d) = (k,a) := by
  induction xs generalizing d with
  | nil => simp at ha
  | cons b xs ih =>
    rw [List.foldl_cons]
    by_cases he : b.2 = k
    · have hb := h b (by simp) he
      simp only [lookupStep,he,ite_true,hb]
      exact fold_lookupStep_preserve xs k a (fun c hc => h c (by simp [hc]))
    · have hb : lookupStep (k,d) b = (k,d) := by simp [lookupStep,Ne.symm he]
      rw [hb]
      apply ih
      · rcases List.mem_cons.mp ha with hh | hh
        · exact (he (congrArg Prod.snd hh).symm).elim
        · exact hh
      · exact fun c hc => h c (by simp [hc])

@[simp] theorem lookup_ofFn {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    lookup (List.ofFn f) i.val d = f i := by
  apply congrArg Prod.snd (fold_lookupStep_of_mem ((List.ofFn f).zipIdx)
    i.val d (f i) ?_ ?_)
  · apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simp, ?_⟩
    simp
  · intro b hb he
    obtain ⟨hlo,hhi,hval⟩ := List.mem_zipIdx hb
    simpa [he] using hval

@[simp] theorem write_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) (b : Bool) :
    write (List.ofFn f) i.val b = List.ofFn (Function.update f i b) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp only [write,List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add]
    by_cases hi : k = i.val
    · subst k
      simp
    · have hn : (⟨k, by simpa using hk'⟩ : Fin n) ≠ i := by
        intro hh; exact hi (congrArg Fin.val hh)
      simp [hi,Function.update_of_ne hn]

end AmplitudeNorm.MonomialMachineLists
