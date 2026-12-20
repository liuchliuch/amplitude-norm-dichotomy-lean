import AmplitudeNorm.ProductMachineRaw

/-! Each live vector follows a single word of fixed unary matrices. No sum over
wire trajectories or exponential state vector is stored by the raw machine. -/
noncomputable section
namespace AmplitudeNorm.ProductMachineWordTrace
open ProductMachineTransition ProductMachineRaw MonomialMachineLists RelationalOracle
variable (G : Library) (D : ProductMachineFieldSemantics.LocalData G)
abbrev Letter := (g : Fin G.gateCount) × Fin (G.arity g)
def initial : Option Bool → Vec G
  | none => (0,0)
  | some false => (1,0)
  | some true => (0,1)
def word : List (Letter G) → Option Bool → Vec G
  | [], b => initial G b
  | a::as, b => unary G (D.unary a.1 a.2) (word as b)
def Traced (k : ℕ) (v : Vec G) : Prop :=
  ∃ w b, w.length ≤ k ∧ v = word G D w b

theorem traced_mono {k l : ℕ} (h : k ≤ l) {v : Vec G} (hv : Traced G D k v) :
    Traced G D l v := by
  obtain ⟨w,b,hw,hv⟩ := hv
  exact ⟨w,b,hw.trans h,hv⟩

theorem lookup_traced {k : ℕ} (xs : List (Vec G)) (h : ∀ v ∈ xs, Traced G D k v)
    (i : ℕ) : Traced G D k (lookup xs i (0,0)) := by
  rcases fold_lookupStep_choice xs.zipIdx (i,(0,0)) with hz | ⟨a,ha,hz⟩
  · exact ⟨[],none,Nat.zero_le _,hz⟩
  · change lookup xs i (0,0) = a.1 at hz
    rw [hz]
    apply h a.1
    rw [(List.mem_zipIdx ha).2.2]
    exact List.getElem_mem _

theorem unary_traced {k : ℕ} (a : Letter G) (v : Vec G) (h : Traced G D k v) :
    Traced G D (k+1) (unary G (D.unary a.1 a.2) v) := by
  obtain ⟨w,b,hw,rfl⟩ := h
  exact ⟨a::w,b,by simp; omega,rfl⟩

theorem writeVec_traced {k : ℕ} (xs : List (Vec G)) (h : ∀ v ∈ xs, Traced G D k v)
    (i : ℕ) (v : Vec G) (hv : Traced G D k v) :
    ∀ u ∈ writeVec G xs i v, Traced G D k u := by
  intro u hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  split_ifs
  · exact hv
  · apply h q.1
    rw [(List.mem_zipIdx hq).2.2]
    exact List.getElem_mem _

theorem updatePorts_traced {k : ℕ} (g : Fin G.gateCount)
    (is : List (Fin (G.arity g))) (old xs : List (Vec G)) (ports : List ℕ)
    (ho : ∀ v ∈ old, Traced G D k v) (hx : ∀ v ∈ xs, Traced G D (k+1) v) :
    ∀ v ∈ updatePorts G (D.perm g) (D.unary g) is (old,ports) xs,
      Traced G D (k+1) v := by
  induction is generalizing xs with
  | nil => exact hx
  | cons i is ih =>
    apply ih
    apply writeVec_traced G D xs hx
    exact unary_traced G D ⟨g,i⟩ _ (lookup_traced G D old ho _)

theorem selectGates_traced {k : ℕ} (gs : List (Fin G.gateCount))
    (s : State G) (a : RawGate)
    (hs : ∀ v ∈ s.2, Traced G D k v) :
    ∀ v ∈ (selectGates G D gs s a).2, Traced G D (k+1) v := by
  induction gs with
  | nil => exact fun v hv => traced_mono G D (Nat.le_succ k) (hs v hv)
  | cons g gs ih =>
    simp only [selectGates]
    split_ifs
    · exact updatePorts_traced G D g _ s.2 s.2 a.2 hs
        (fun v hv => traced_mono G D (Nat.le_succ k) (hs v hv))
    · exact ih

theorem run_traced {k : ℕ} (gs : List RawGate)
    (s : State G) (hs : ∀ v ∈ s.2, Traced G D k v) :
    ∀ v ∈ (ProductMachineRaw.run G D gs s).2, Traced G D (k+gs.length) v := by
  induction gs generalizing k s with
  | nil => simpa [ProductMachineRaw.run] using hs
  | cons a gs ih =>
    have hh := ih (step G D s a) (selectGates_traced G D _ s a hs)
    simpa only [ProductMachineRaw.run, List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1] using hh

def ScalarTraced (k : ℕ) (x : G.fixedField) : Prop :=
  ∃ w : List (Fin G.gateCount), w.length ≤ k ∧ x = (w.map D.scalar).prod

theorem scalarTraced_mono {k l : ℕ} (h : k ≤ l) {x : G.fixedField}
    (hx : ScalarTraced G D k x) : ScalarTraced G D l x := by
  obtain ⟨w,hw,hx⟩ := hx
  exact ⟨w,hw.trans h,hx⟩

theorem selectGates_scalarTraced {k : ℕ} (gs : List (Fin G.gateCount))
    (s : State G) (a : RawGate) (hs : ScalarTraced G D k s.1) :
    ScalarTraced G D (k+1) (selectGates G D gs s a).1 := by
  induction gs with
  | nil => exact scalarTraced_mono G D (Nat.le_succ k) hs
  | cons g gs ih =>
    simp only [selectGates]
    split_ifs
    · obtain ⟨w,hw,he⟩ := hs
      exact ⟨g::w,by simp; omega,by simp [gateStep,he]⟩
    · exact ih

theorem run_scalarTraced {k : ℕ} (gs : List RawGate) (s : State G)
    (hs : ScalarTraced G D k s.1) :
    ScalarTraced G D (k+gs.length) (ProductMachineRaw.run G D gs s).1 := by
  induction gs generalizing k s with
  | nil => simpa [ProductMachineRaw.run] using hs
  | cons a gs ih =>
    have hh := ih (step G D s a) (selectGates_scalarTraced G D _ s a hs)
    simpa only [ProductMachineRaw.run, List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1] using hh

end AmplitudeNorm.ProductMachineWordTrace
