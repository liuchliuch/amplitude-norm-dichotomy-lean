import AmplitudeNorm.FixedFieldCoordinates
import AmplitudeNorm.MonomialMachineLists

/-! Genuine binary TM2 machines for local-vector arithmetic and ordered port
updates. A variable circuit fold still requires its intermediate size bound. -/
noncomputable section
namespace AmplitudeNorm.ProductMachineTransition
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open AmplitudeNorm.MonomialMachineLists

abbrev Vec (G : Library) := G.fixedField × G.fixedField
def vecEncoding (G : Library) := G.fieldEncoding.prod G.fieldEncoding
abbrev State (G : Library) := G.fixedField × List (Vec G)
def stateEncoding (G : Library) := G.fieldEncoding.prod (vecEncoding G).list

/-- Four fixed-constant multiplications and two exact additions. -/
def unary (G : Library) (A : Matrix Bool Bool G.fixedField) (v : Vec G) : Vec G :=
  (A false false * v.1 + A false true * v.2,
   A true false * v.1 + A true true * v.2)

theorem fp_unary (G : Library) (A : Matrix Bool Bool G.fixedField) :
    FP (vecEncoding G) (vecEncoding G) (unary G A) := by
  have hx := fp_fst G.fieldEncoding G.fieldEncoding
  have hy := fp_snd G.fieldEncoding G.fieldEncoding
  have ht (a : G.fixedField) := (fp_const (vecEncoding G) G.fieldEncoding a).pair hx
  have hu (a : G.fixedField) := (fp_const (vecEncoding G) G.fieldEncoding a).pair hy
  have hrow (b : Bool) := (((ht (A b false)).comp G.fp_field_multiplication).pair
    ((hu (A b true)).comp G.fp_field_multiplication)).comp G.fp_field_addition
  exact (hrow false).pair (hrow true)

def writeVec (G : Library) (xs : List (Vec G)) (k : ℕ) (v : Vec G) : List (Vec G) :=
  xs.zipIdx.map (fun q => if q.2 = k then v else q.1)

theorem fp_writeVec (G : Library) :
    FP ((vecEncoding G).list.prod (BitEncoding.nat.prod (vecEncoding G)))
      (vecEncoding G).list (fun q => writeVec G q.1 q.2.1 q.2.2) := by
  let e := vecEncoding G
  let ec := BitEncoding.nat.prod e
  let ei := e.prod BitEncoding.nat
  have hc := fp_fst ec ei
  have hi := fp_snd ec ei
  have hk := hc.comp (fp_fst BitEncoding.nat e)
  have hv := hc.comp (fp_snd BitEncoding.nat e)
  have hj := hi.comp (fp_snd e BitEncoding.nat)
  have hx := hi.comp (fp_fst e BitEncoding.nat)
  have ht := (hj.pair hk).comp NatListSumMachines.fp_equal
  have hm := ListContextMachines.fp_mapWithContext ec ei e
    (fun q => if q.2.2 = q.1.1 then q.1.2 else q.2.1) (ht.ite hv hx)
  have hs := fp_snd e.list ec
  have hz := (fp_fst e.list ec).comp (ListIndexMachines.fp_zipIdx e)
  exact (hs.pair hz).comp hm

/-- Original vectors and placement are retained while output vectors are patched,
so a gate permutation never reads an already overwritten port. -/
abbrev Context (G : Library) := List (Vec G) × List ℕ
def contextEncoding (G : Library) := (vecEncoding G).list.prod BitEncoding.nat.list

def portUpdate (G : Library) (A : Matrix Bool Bool G.fixedField) (i j : ℕ)
    (q : Context G × List (Vec G)) : List (Vec G) :=
  writeVec G q.2 (lookup q.1.2 j 0)
    (unary G A (lookup q.1.1 (lookup q.1.2 i 0) (0,0)))

theorem fp_portUpdate (G : Library) (A : Matrix Bool Bool G.fixedField) (i j : ℕ) :
    FP ((contextEncoding G).prod (vecEncoding G).list) (vecEncoding G).list
      (portUpdate G A i j) := by
  let e := (contextEncoding G).prod (vecEncoding G).list
  have hc := fp_fst (contextEncoding G) (vecEncoding G).list
  have hs := fp_snd (contextEncoding G) (vecEncoding G).list
  have hx := hc.comp (fp_fst (vecEncoding G).list BitEncoding.nat.list)
  have hw := hc.comp (fp_snd (vecEncoding G).list BitEncoding.nat.list)
  have hp (k : ℕ) := (hw.pair (fp_const e BitEncoding.nat k)).comp (fp_lookup BitEncoding.nat 0)
  have hv := ((hx.pair (hp i)).comp (fp_lookup (vecEncoding G) (0,0))).comp (fp_unary G A)
  exact (hs.pair ((hp j).pair hv)).comp (fp_writeVec G)

def updatePorts {m : ℕ} (G : Library) (p : Equiv.Perm (Fin m))
    (A : Fin m → Matrix Bool Bool G.fixedField) :
    List (Fin m) → Context G → List (Vec G) → List (Vec G)
  | [], _, xs => xs
  | i::is, ctx, xs => updatePorts G p A is ctx (portUpdate G (A i) i.val (p i).val (ctx,xs))

theorem fp_updatePorts {m : ℕ} (G : Library) (p : Equiv.Perm (Fin m))
    (A : Fin m → Matrix Bool Bool G.fixedField) (is : List (Fin m)) :
    FP ((contextEncoding G).prod (vecEncoding G).list) (vecEncoding G).list
      (fun q => updatePorts G p A is q.1 q.2) := by
  induction is with
  | nil => exact fp_snd _ _
  | cons i is ih =>
    exact ((fp_fst _ _).pair (fp_portUpdate G (A i) i.val (p i).val)).comp ih

def gateStep {m : ℕ} (G : Library) (p : Equiv.Perm (Fin m))
    (c : G.fixedField) (A : Fin m → Matrix Bool Bool G.fixedField)
    (q : State G × List ℕ) : State G :=
  (c*q.1.1, updatePorts G p A (List.finRange m) (q.1.2,q.2) q.1.2)

theorem fp_gateStep {m : ℕ} (G : Library) (p : Equiv.Perm (Fin m))
    (c : G.fixedField) (A : Fin m → Matrix Bool Bool G.fixedField) :
    FP ((stateEncoding G).prod BitEncoding.nat.list) (stateEncoding G)
      (gateStep G p c A) := by
  have hs := fp_fst (stateEncoding G) BitEncoding.nat.list
  have hw := fp_snd (stateEncoding G) BitEncoding.nat.list
  have hd := hs.comp (fp_fst G.fieldEncoding (vecEncoding G).list)
  have hx := hs.comp (fp_snd G.fieldEncoding (vecEncoding G).list)
  have hd' := ((fp_const _ G.fieldEncoding c).pair hd).comp G.fp_field_multiplication
  have hx' := ((hx.pair hw).pair hx).comp (fp_updatePorts G p A (List.finRange m))
  exact hd'.pair hx'

@[simp] theorem writeVec_length (G : Library) (xs : List (Vec G)) (k : ℕ) (v : Vec G) :
    (writeVec G xs k v).length = xs.length := by simp [writeVec]

@[simp] theorem updatePorts_length {m : ℕ} (G : Library) (p : Equiv.Perm (Fin m))
    (A : Fin m → Matrix Bool Bool G.fixedField) (is : List (Fin m))
    (ctx : Context G) (xs : List (Vec G)) :
    (updatePorts G p A is ctx xs).length = xs.length := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih => simp [updatePorts, ih, portUpdate]

end AmplitudeNorm.ProductMachineTransition
