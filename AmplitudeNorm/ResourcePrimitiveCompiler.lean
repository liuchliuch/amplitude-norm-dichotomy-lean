import AmplitudeNorm.DualRailResourceCompiler
import AmplitudeNorm.ResourceNetworkTensor
import AmplitudeNorm.ResourceSimulationError
import AmplitudeNorm.CompilerPrecisionSchedule

/-! The proved local resource theorem, repackaged as an actual dyadic physical
compiler with a genuinely computable exact scalar in its own fixed data field.
No efficient physical-code compiler is an additional premise. -/
noncomputable section
namespace AmplitudeNorm.ResourcePrimitiveCompiler
open PlanarHom Complexity
open ResourceNetworkMachine ResourceSimulationError
open PhysicalCompilerWord CompilerResourceExtraction DualRailResource

/-- Remove only the empty input index. This is a boundary relabeling. -/
def removeEmptyInput {G : Library} {a b : ℕ} (T : Gadget G (0+a) b) : Gadget G a b :=
  LiveWireNetwork.rewire T (finCongr (Nat.zero_add a)) (Equiv.refl _)

theorem fp_removeEmptyInput {G : Library} {a b : ℕ} {X : Type} (e : BitEncoding X)
    (T : X → Gadget G (0+a) b) (hT : FP e codec (fun x => raw (T x))) :
    FP e codec (fun x => raw (removeEmptyInput (T x))) := by
  have h := hT.comp (fp_fixedRewire
    (List.ofFn (fun j => ((finCongr (Nat.zero_add a)).symm j).val))
    (List.ofFn (fun j : Fin b => j.val)))
  apply h.congr
  intro x
  exact fixedRewire_raw (T x) (finCongr (Nat.zero_add a)) (Equiv.refl _)

theorem removeEmptyInput_operator {G : Library} {k a b : ℕ}
    (P : Gadget G 0 k) (D : Gadget G (k+a) b) :
    operator (removeEmptyInput (attachExtract P D)) = attachedOperator P D := by
  have hi (x : Bits a) : x ∘ finCongr (Nat.zero_add a)=CircuitTensor.join Fin.elim0 x := by
    funext j
    refine Fin.addCases (fun i => Fin.elim0 i) (fun i => ?_) j
    simp only [CircuitTensor.join,Fin.append_right,Function.comp_apply]
    congr 1
    apply Fin.ext
    simp
  have hm : (removeEmptyInput (attachExtract P D)).matrix =
      fun y x => (attachExtract P D).matrix y (CircuitTensor.join Fin.elim0 x) := by
    ext y x
    rw [removeEmptyInput,LiveWireNetwork.rewire_matrix,hi]
    rfl
  unfold operator attachedOperator
  rw [hm]

/-- All fields refer to the same emitted physical gadget and the same scalar. -/
structure Dyadic (G : Library) (s : Shape) (M : DualRailResource.Operator s) where
  field : AlgebraicDataField
  physical : ℕ → Gadget G (2*s.inputs) (2*s.outputs)
  scalar : ℕ → field.fixedField
  physical_fp : FP BitEncoding.unaryNat codec (fun d => raw (physical d))
  scalar_fp : FP BitEncoding.unaryNat field.fieldEncoding scalar
  scalar_ne_zero : ∀d, scalar d ≠ 0
  error : ∀d, ‖((scalar d : ℂ)⁻¹) • operator (physical d)-encodedOperator s M‖ ≤ (1/2:ℝ)^d

/-- A fixed depth offset turns the genuine geometric compiler into the fully
serialized dyadic local primitive used by whole-reference substitution. -/
theorem exists_dyadic {G : Library} {s : Shape} {M : DualRailResource.Operator s}
    {β : Gadget G 2 0} {κ : ℂ} (h : LocalCompiler G s M β κ) : Nonempty (Dyadic G s M) := by
  obtain ⟨R,hR,t,letters,x,f,approx,F,eval,logBound,hlog,hf,ha,he,hcorrect⟩ := h
  obtain ⟨N,hN⟩ := CompilerPrecisionSchedule.exists_offset (‖κ‖⁻¹*(R:ℝ))
  let words : ℕ → List ℕ := fun d => f (N+d)
  have hwords : FP BitEncoding.unaryNat BitEncoding.nat.list words :=
    CompilerPrecisionSchedule.fp_precision_offset f hf N
  let physical : ℕ → Gadget G (2*s.inputs) (2*s.outputs) := fun d =>
    removeEmptyInput (extracted letters x (extractor s β) (words d))
  let scalar : ℕ → F.fixedField := fun d => eval (words d)
  have hp : FP BitEncoding.unaryNat codec (fun d => raw (physical d)) :=
    fp_removeEmptyInput BitEncoding.unaryNat _ (hwords.comp (fp_extracted letters x (extractor s β)))
  refine ⟨⟨F,physical,scalar,hp,hwords.comp he,?_,?_⟩⟩
  · intro d hz
    obtain ⟨w,lam,hfw,hlen,hlam,halg,herr,hlg,hval,ha⟩ := hcorrect (N+d)
    have hc : (scalar d : ℂ)=0 := congrArg (fun z : F.fixedField => (z:ℂ)) hz
    change (eval (f (N+d)) : ℂ)=0 at hc
    rw [hval] at hc
    exact hlam hc
  · intro d
    obtain ⟨w,lam,hfw,hlen,hlam,halg,herr,hlg,hval,ha⟩ := hcorrect (N+d)
    have hphys : physical d=removeEmptyInput
        (attachExtract ((compile letters w).pinInput x) (extractor s β)) := by
      dsimp only [physical,words,extracted]
      rw [hfw,compileNat_map_val]
    rw [hphys,removeEmptyInput_operator]
    change ‖(eval (f (N+d)) : ℂ)⁻¹ • attachedOperator ((compile letters w).pinInput x)
      (extractor s β)-encodedOperator s M‖ ≤ _
    rw [hval]
    apply herr.trans
    simpa only [mul_assoc] using hN d

end AmplitudeNorm.ResourcePrimitiveCompiler
