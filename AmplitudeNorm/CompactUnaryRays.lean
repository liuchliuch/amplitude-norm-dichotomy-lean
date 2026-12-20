import AmplitudeNorm.CompactUnaryMarginal
import AmplitudeNorm.ProjectiveGrid

/-! Preparability consequences required by the compact coherent argument:
actual coherent approximants, actual complementary coherent rays, and an actual
four-point projective grid. No finiteness assumption on all preparable rays. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Coherence is an open coordinate condition, so closure cannot create it
without an actual coherent forward preparation. -/
theorem actual_coherence_of_closure {G : Library}
    (v : Matrix (Bits 1) (Bits 0) ℂ)
    (hv : v ∈ closure (Set.range (fun S : Gadget G 0 1 => S.matrix)))
    (h₀ : v (fun _ => false) Fin.elim0 ≠ 0)
    (h₁ : v (fun _ => true) Fin.elim0 ≠ 0) : G.HasForwardCoherence := by
  by_contra hn
  let Z : Set (Matrix (Bits 1) (Bits 0) ℂ) :=
    {M | M (fun _ => false) Fin.elim0 = 0 ∨ M (fun _ => true) Fin.elim0 = 0}
  have hZ : IsClosed Z :=
    (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  have hs : Set.range (fun S : Gadget G 0 1 => S.matrix) ⊆ Z := by
    rintro M ⟨S, rfl⟩
    by_contra h
    change ¬ (_ = 0 ∨ _ = 0) at h
    push Not at h
    exact hn ⟨S, h⟩
  exact ((closure_minimal hs hZ) hv).elim h₀ h₁

def rayCoordinates {G : Library} (S : Gadget G 0 1) : ℂ × ℂ :=
  (S.matrix (fun _ => false) Fin.elim0, S.matrix (fun _ => true) Fin.elim0)

theorem state_ne_zero_iff {G : Library} (S : Gadget G 0 1) :
    S.matrix ≠ 0 ↔ ProjectiveGrid.NonzeroRay (rayCoordinates S) := by
  constructor
  · intro h
    by_contra hn
    change ¬ (_ ≠ 0 ∨ _ ≠ 0) at hn
    push Not at hn
    apply h
    ext y z
    have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    rw [hy, hz]
    cases y 0
    · exact hn.1
    · exact hn.2
  · intro h hz
    exact h.elim (fun h => h (by simp [rayCoordinates, hz]))
      (fun h => h (by simp [rayCoordinates, hz]))

theorem coherent_orthogonal_coherent (a b : ℂ × ℂ)
    (ha₀ : a.1 ≠ 0) (ha₁ : a.2 ≠ 0) (hb : ProjectiveGrid.NonzeroRay b)
    (horth : star a.1 * b.1 + star a.2 * b.2 = 0) : b.1 ≠ 0 ∧ b.2 ≠ 0 := by
  constructor
  · intro h
    have h' : b.2 = 0 := (mul_eq_zero.mp (by simpa [h] using horth)).resolve_left
      (star_ne_zero.mpr ha₁)
    exact hb.elim (fun hn => hn h) (fun hn => hn h')
  · intro h
    have h' : b.1 = 0 := (mul_eq_zero.mp (by simpa [h] using horth)).resolve_left
      (star_ne_zero.mpr ha₀)
    exact hb.elim (fun hn => hn h') (fun hn => hn h)

theorem coherent_orthogonal_distinct (a b : ℂ × ℂ)
    (ha₀ : a.1 ≠ 0) (ha₁ : a.2 ≠ 0) (hb : ProjectiveGrid.NonzeroRay b)
    (horth : star a.1 * b.1 + star a.2 * b.2 = 0) : ProjectiveGrid.DistinctRays a b := by
  intro he
  have hn : star a.1 * a.1 + star a.2 * a.2 ≠ 0 := by
    have hp : 0 < Complex.normSq a.1 + Complex.normSq a.2 :=
      add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha₀) (Complex.normSq_nonneg _)
    have heq : star a.1 * a.1 + star a.2 * a.2 =
        ((Complex.normSq a.1 + Complex.normSq a.2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [heq]
    exact_mod_cast ne_of_gt hp
  have hz : (star a.1 * a.1 + star a.2 * a.2) * b.1 = 0 := by
    linear_combination a.1 * horth - star a.2 * he
  exact (coherent_orthogonal_coherent a b ha₀ ha₁ hb horth).1
    ((mul_eq_zero.mp hz).resolve_left hn)

/-- A coherent actual ray has an actual coherent orthogonal complement,
and the two are projectively distinct. -/
theorem exists_coherent_orthogonal_state {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 1)
    (h₀ : (rayCoordinates S).1 ≠ 0) (h₁ : (rayCoordinates S).2 ≠ 0) :
    ∃ R : Gadget (DaggerLibrary.library G) 0 1,
      (rayCoordinates R).1 ≠ 0 ∧ (rayCoordinates R).2 ≠ 0 ∧
      ProjectiveGrid.DistinctRays (rayCoordinates S) (rayCoordinates R) ∧
      ∑ x, star (S.matrix x Fin.elim0) * R.matrix x Fin.elim0 = 0 := by
  obtain ⟨R, hRn, ho⟩ := exists_orthogonal_state hG S ((state_ne_zero_iff S).mpr (Or.inl h₀))
  have hR := (state_ne_zero_iff R).mp hRn
  have horth : star (rayCoordinates S).1 * (rayCoordinates R).1 +
      star (rayCoordinates S).2 * (rayCoordinates R).2 = 0 := by
    simpa only [unary_sum, rayCoordinates] using ho
  obtain ⟨hr₀, hr₁⟩ := coherent_orthogonal_coherent _ _ h₀ h₁ hR horth
  exact ⟨R, hr₀, hr₁, coherent_orthogonal_distinct _ _ h₀ h₁ hR horth, ho⟩

/-- A coherent ray produces four pairwise distinct actual projective rays:
the computational pair, the seed, and its constructed orthogonal complement. -/
theorem exists_four_actual_rays {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence) :
    ∃ F : Fin 4 → Gadget (DaggerLibrary.library G) 0 1,
      (∀ i, ProjectiveGrid.NonzeroRay (rayCoordinates (F i))) ∧
      Pairwise (fun i j => ProjectiveGrid.DistinctRays (rayCoordinates (F i))
        (rayCoordinates (F j))) := by
  obtain ⟨S, h₀, h₁⟩ := hcoh
  obtain ⟨R, hr₀, hr₁, hsr, _⟩ := exists_coherent_orthogonal_state hG S h₀ h₁
  let F : Fin 4 → Gadget (DaggerLibrary.library G) 0 1 :=
    ![LiveWireNetwork.prepare _ (fun _ => false), LiveWireNetwork.prepare _ (fun _ => true), S, R]
  refine ⟨F, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [F, rayCoordinates, ProjectiveGrid.NonzeroRay, LiveWireNetwork.prepare_matrix]
    · simp [F, rayCoordinates, ProjectiveGrid.NonzeroRay, LiveWireNetwork.prepare_matrix]
    · exact Or.inl h₀
    · exact Or.inl hr₀
  · intro i j hij
    have hb : (fun _ : Fin 1 => false) ≠ (fun _ => true) := by decide
    have hbt : (fun _ : Fin 1 => true) ≠ (fun _ => false) := Ne.symm hb
    change (rayCoordinates S).1 ≠ 0 at h₀
    change (rayCoordinates S).2 ≠ 0 at h₁
    unfold ProjectiveGrid.DistinctRays at hsr ⊢
    fin_cases i <;> fin_cases j <;>
      simp_all [F, rayCoordinates, LiveWireNetwork.prepare_matrix, hb, hbt] <;>
      first | exact Ne.symm hsr | exact Ne.symm h₀ | exact Ne.symm h₁ | exact Ne.symm hr₀ | exact Ne.symm hr₁

end AmplitudeNorm.CompactUnary
