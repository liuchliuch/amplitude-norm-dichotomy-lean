import AmplitudeNorm.PairingMatrixAlgebra

namespace AmplitudeNorm.FramedPhysicalPairing
open PhysicalFlowClosure PhysicalPairingFrame PhysicalPairingResource PairingMatrixAlgebra
open PhysicalTensorFlows PhysicalHopping CircuitTensor GadgetTensor SharedRailBracket
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def frameLieHom (D : DiagonalUnaryFrame) (n : ℕ) : QMatrix n →ₗ⁅ℝ⁆ QMatrix n where
  toFun := D.conjugate
  map_add' := by intro A B; ext y x; simp [DiagonalUnaryFrame.conjugate,mul_add,add_mul]
  map_smul' := by
    intro r A
    ext y x
    simp only [DiagonalUnaryFrame.conjugate,Matrix.smul_apply,Complex.real_smul,RingHom.id_apply]
    ring
  map_lie' := by
    intro A B
    change D.conjugate (A*B-B*A) = D.conjugate A * D.conjugate B-D.conjugate B*D.conjugate A
    have hs : D.conjugate (A*B-B*A)=D.conjugate (A*B)-D.conjugate (B*A) := by
      ext y x; simp [DiagonalUnaryFrame.conjugate,mul_sub,sub_mul]
    rw [hs,D.conjugate_mul,D.conjugate_mul]

noncomputable def framedLie (D : DiagonalUnaryFrame) (G : Library) (n : ℕ) : LieSubalgebra ℝ (QMatrix n) :=
  (physicalLie G n).map (frameLieHom D n)

theorem mem_framedLie (D : DiagonalUnaryFrame) (G : Library) (n : ℕ) (M : QMatrix n) :
    M ∈ framedLie D G n ↔ ∃ X, X ∈ physicalLie G n ∧ D.conjugate X = M := Iff.rfl

theorem frame_smul (D : DiagonalUnaryFrame) {n : ℕ} (z : ℂ) (M : QMatrix n) :
    D.conjugate (z • M) = z • D.conjugate M := by
  ext y x
  simp only [DiagonalUnaryFrame.conjugate,Matrix.smul_apply,smul_eq_mul]
  ring

/-- An actual reversible antidiagonal conjugates the physically derived hopping. -/
theorem weighted_pairing_generator {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (hF : anti p q ∈ physicalClosure G 1) (v : Bool) :
    (if v then p/q else q/p) • pairing (!v) ∈ physicalLie G 2 := by
  let u : (QMatrix 2)ˣ := Units.map (liftRingHom (left 1 1)).toMonoidHom (antiUnit p q hp hq)
  have hu : (u : QMatrix 2) ∈ physicalClosure G 2 := lift_mem_closure (left 1 1) hF
  have hi : ((u⁻¹ : (QMatrix 2)ˣ) : QMatrix 2) ∈ physicalClosure G 2 :=
    lift_mem_closure (left 1 1) (smul_mem_closure (p*q)⁻¹ (inv_ne_zero (mul_ne_zero hp hq)) hF)
  have hg := unit_conjugate_generator u hu hi (hopping_generator hG hf v)
  change (CircuitUnitarity.liftMatrix (left 1 1) (anti p q) * hopping v *
    CircuitUnitarity.liftMatrix (left 1 1) ((p*q)⁻¹ • anti p q)) ∈ physicalLie G 2 at hg
  rw [lift_left_tensor,lift_left_tensor,anti_conjugate_hopping p q hp hq v] at hg
  exact hg

/-- The same common unitary frame balances both pairing directions exactly. -/
theorem balanced_pairing_frame (D : DiagonalUnaryFrame) (p q c : ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hD : D.entry false=1)
    (hF : D.conjugate (anti p q)=c • anti 1 1) (v : Bool) :
    D.conjugate ((if v then p/q else q/p) • pairing (!v)) = pairing (!v) := by
  have h01 := congrArg (fun M : QMatrix 1 => M (fun _ => false) (fun _ => true)) hF
  have h10 := congrArg (fun M : QMatrix 1 => M (fun _ => true) (fun _ => false)) hF
  simp only [DiagonalUnaryFrame.conjugate,DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_one,
    anti,hD,star_one,one_mul,mul_one,Matrix.smul_apply,smul_eq_mul,ite_true,ite_false] at h01 h10
  have he : (starRingEnd ℂ) (D.entry true)*q=p*D.entry true := h10.trans h01.symm
  have hz : D.entry true ≠ 0 := by
    intro hz
    have hh := D.unit_modulus true
    simp [hz] at hh
  have hn : (starRingEnd ℂ) (D.entry true)*D.entry true=1 := by
    simpa only [Complex.star_def,D.unit_modulus,one_pow,Complex.ofReal_one] using Complex.conj_mul' (D.entry true)
  have hqrel : q=p*(D.entry true)^2 := by
    calc
      q = ((starRingEnd ℂ) (D.entry true)*D.entry true)*q := by rw [hn,one_mul]
      _ = ((starRingEnd ℂ) (D.entry true)*q)*D.entry true := by ring
      _ = _ := by rw [he]; ring
  have hfactor : (if v then p/q else q/p) *
      (star (D.entry (!v))*D.entry (!(!v)))^2 = 1 := by
    cases v
    · simp [hD]
      calc
        _ = ((starRingEnd ℂ) (D.entry true)*D.entry true)^2 := by rw [hqrel]; field_simp
        _ = 1 := by rw [hn]; norm_num
    · simp [hD]
      rw [hqrel]
      field_simp
  rw [frame_smul,pairing_frame,smul_smul,hfactor,one_smul]

/-- In a single algebraic diagonal unitary frame, both genuine real pairings and
both genuine real hoppings are available. No frame is claimed to be a physical gate. -/
theorem exists_real_pairing_frame {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hf : G.HasUnaryFilter) (hW : ¬ SelectedSectorWords.AllSelectedWeight G) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧ D.entry false=1 ∧
      (∀ v, pairing v ∈ framedLie D G 2) ∧ (∀ v, hopping v ∈ framedLie D G 2) := by
  obtain ⟨p,q,D,c,hp,hq,hc,hDa,hD0,hF,hconj⟩ := exists_balanced_flip hG hf hW
  have hp0 : p≠0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have hq0 : q≠0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  refine ⟨D,hDa,hD0,?_,?_⟩
  · intro v
    rw [mem_framedLie]
    refine ⟨(if !v then p/q else q/p) • pairing (!(!v)),
      weighted_pairing_generator hG hf p q hp0 hq0 hF (!v),?_⟩
    simpa only [Bool.not_not] using balanced_pairing_frame D p q c hp0 hq0 hD0 hconj (!v)
  · intro v
    exact ⟨hopping v,hopping_generator hG hf v,hopping_frame_fixed D v⟩

end AmplitudeNorm.FramedPhysicalPairing
