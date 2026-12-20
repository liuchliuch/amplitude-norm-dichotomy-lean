import AmplitudeNorm.CompactRecoveryRayFrameCoordinates
import AmplitudeNorm.CompactOctahedronRecoveryGeometry

/-! An actual coherent seed in a Bloch octahedron determines a single
algebraic diagonal phase frame. All unary rays become literal Pauli rays,
and the same actual seed is a plus ray in those coordinates. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CompactOctahedronRecovery CliffordAlgebraic

/-- The frame entries are 1 and the ratio of two actual algebraic gadget
amplitudes. No algebraic square root or physical frame gate is needed. -/
theorem octahedron_algebraic_pauli_frame {G : Library}
    (ho : HasBlochOctahedron (DaggerLibrary.library G))
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence) :
    ∃ (D : AlgebraicDiagonalFrame) (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ),
      z ≠ 0 ∧ FramedUnaryPauliAxes G D.frame ∧
      ∀ b : Bits 1, frameVector D.frame (fun x => R.matrix x Fin.elim0) b = z := by
  obtain ⟨a,b,ha,hb,hab,hcover⟩ := ho
  obtain ⟨R,h0,h1⟩ := hcoh
  let p := rayCoordinates R
  have hp0 : p.1 ≠ 0 := h0
  have hp1 : p.2 ≠ 0 := h1
  have hRn : R.matrix ≠ 0 := by
    intro hz
    exact h0 (by rw [hz]; rfl)
  have hseed := hcover R hRn
  let Z := LiveWireNetwork.prepare (DaggerLibrary.library G) (fun _ : Fin 1 => false)
  have hZn : Z.matrix ≠ 0 := by
    intro he
    have hh := congrArg (fun M => M (fun _ : Fin 1 => false) Fin.elim0) he
    simp [Z, LiveWireNetwork.prepare_matrix] at hh
  have hZ : InAxisOctahedron a b blochZ := by
    simpa only [Z, bloch_computational_false] using hcover Z hZn
  have hbal : Complex.normSq p.1 = Complex.normSq p.2 :=
    coherent_octahedron_balanced ha hb hab hZ p hp0 hp1 hseed
  let t := p.2 / p.1
  have ht : Complex.normSq t = 1 := by
    rw [show t = p.2 / p.1 from rfl, Complex.normSq_div, ← hbal]
    exact div_self (ne_of_gt (Complex.normSq_pos.mpr hp0))
  have hta : IsAlgebraic ℚ t :=
    algebraic_div (R.matrix_isAlgebraic _ _) (R.matrix_isAlgebraic _ _)
  let D : AlgebraicDiagonalFrame := {
    frame := ratioFrame t ht
    algebraic := by
      intro b
      cases b
      · exact isAlgebraic_one
      · exact hta }
  have hseed' : bloch p = bloch (1,t) := by
    apply bloch_eq_of_same_ray p (1,t) (Or.inl hp0) (Or.inl one_ne_zero)
    change p.1 * (p.2 / p.1) = 1 * p.2
    rw [mul_div_cancel₀ _ hp0, one_mul]
  have hnotZ : bloch p ≠ blochZ := by
    intro he
    have hh := same_ray_of_bloch_eq p (1,0) (Or.inl hp0) (Or.inl one_ne_zero)
      (he.trans (bloch_second_zero 1 one_ne_zero).symm)
    exact hp1 (by simpa using hh.symm)
  have hnotNZ : bloch p ≠ -blochZ := by
    intro he
    have hh := same_ray_of_bloch_eq p (0,1) (Or.inl hp0) (Or.inr one_ne_zero)
      (he.trans (bloch_first_zero 1 one_ne_zero).symm)
    exact hp0 (by simpa using hh)
  refine ⟨D,R,p.1,hp0,?_,?_⟩
  · intro S d hn
    have hSn : S.matrix ≠ 0 := by
      intro hz
      apply normalized_ne_zero hn
      funext x
      simp [frameVector, hz]
    have hv : ProjectiveGrid.NonzeroRay (rayCoordinates S) := (state_ne_zero_iff S).mp hSn
    have hs := octahedron_rebase ha hb hab hZ hseed hnotZ hnotNZ (hcover S hSn)
    rw [hseed'] at hs
    have hst := framed_stabilizer_of_octahedron t ht (fun x => S.matrix x Fin.elim0) d hn hv hs
    exact ((unary_stabilizer_iff _).mp hst).2
  · intro x
    have hx : x = fun _ => x 0 := (unary_eq_iff _ _).mpr rfl
    rw [hx]
    change frameVector (ratioFrame t ht) (fun y => R.matrix y Fin.elim0) (fun _ => x 0) = p.1
    cases hxb : x 0
    · exact ratioFrame_false t ht _
    · rw [ratioFrame_true]
      change star t * p.2 = p.1
      have he : p.2 = t*p.1 := by dsimp [t]; rw [div_mul_cancel₀ _ hp0]
      have hunit : star t*t = 1 := by rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ht]; rfl
      rw [he, ← mul_assoc, hunit, one_mul]

/-- The original compact octahedral branch is easy, with all coordinate,
actual-state, actual-cup and Choi-classification premises discharged. -/
theorem easy_of_bloch_octahedron {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (ho : HasBlochOctahedron (DaggerLibrary.library G)) : G.IsEasy := by
  obtain ⟨D,R,z,hz,haxes,hR⟩ := octahedron_algebraic_pauli_frame ho hcoh
  exact easy_of_framed_unary_axes hG D haxes R z hz hR

end AmplitudeNorm.CompactRecovery
