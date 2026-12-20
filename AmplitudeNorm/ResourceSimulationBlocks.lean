import AmplitudeNorm.ResourcePrimitiveCompiler
import AmplitudeNorm.ResourceNetworkSubstitution
import AmplitudeNorm.BooleanResourceBlocks

/-! Constructor-by-constructor finite-machine compilation of the literal
resource blocks, followed by the actual whole-reference compiler. -/
noncomputable section
namespace AmplitudeNorm.ResourceSimulationBlocks
open PlanarHom Complexity
open ResourceNetworkMachine ResourcePrimitives BooleanResourceBlocks

/-- Each syntax constructor has a genuine raw-code machine. There is no
assumed polynomial-time block compiler or hidden circuit matrix evaluation. -/
theorem fp_instantiate {G : Library} {X : Type} (e : BitEncoding X)
    (T : (P : Primitive) → X → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (hT : ∀P, FP e codec (fun x => raw (T P x))) {m n : ℕ} (A : Block m n) :
    FP e codec (fun x => raw (A.instantiate (fun P => T P x))) := by
  induction A with
  | primitive P => exact hT P
  | identity n =>
    change FP e codec (fun _ => raw (GadgetNetwork.identity G n))
    exact fp_const _ _ _
  | tensor A B hA hB =>
    apply ((hA.pair hB).comp fp_tensorRaw).congr
    intro x
    exact tensorRaw_raw _ _
  | compose A B hA hB =>
    apply ((hA.pair hB).comp fp_composeRaw).congr
    intro x
    exact composeRaw_raw _ _
  | rewire A input output hA =>
    apply (hA.comp (fp_fixedRewire (List.ofFn (fun j => (input.symm j).val))
      (List.ofFn (fun j => (output.symm j).val)))).congr
    intro x
    exact fixedRewire_raw _ input output

/-- The actual five local reference-gate compilers, built from six physical
primitive compilers and the proved constant-size acyclic block syntax. -/
def gateFamily {G : Library}
    (T : (P : Primitive) → ℕ → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (hT : ∀P, FP BitEncoding.unaryNat codec (fun d => raw (T P d))) :
    GateFamily G CountingReferenceGates.library where
  physical g d := (block g).instantiate (fun P => T P d)
  physical_fp g := fp_instantiate BitEncoding.unaryNat T hT (block g)

/-- Dyadic local resource compilers feed the whole physical compiler directly. -/
def dyadicGateFamily {G : Library}
    (C : (P : Primitive) → ResourcePrimitiveCompiler.Dyadic G (shape P) (ResourcePrimitives.matrix P)) :
    GateFamily G CountingReferenceGates.library :=
  gateFamily (fun P => (C P).physical) (fun P => (C P).physical_fp)

/-- Local resource compilers give a compiler for the whole reference circuit.
The error analysis and counting reduction are separate steps. -/
theorem query_compiler_from_local_resources {G : Library} (β : Gadget G 2 0)
    (κ : Primitive → ℂ)
    (h : ∀P, DualRailResource.LocalCompiler G (shape P) (ResourcePrimitives.matrix P) β (κ P)) :
    ∃ C : (P : Primitive) → ResourcePrimitiveCompiler.Dyadic G (shape P) (ResourcePrimitives.matrix P),
      FP (BitEncoding.unaryNat.prod (RelationalOracle.circuitCodec CountingReferenceGates.library))
        (RelationalOracle.circuitCodec G) (dyadicGateFamily C).query := by
  let C := fun P => Classical.choice (ResourcePrimitiveCompiler.exists_dyadic (h P))
  exact ⟨C,(dyadicGateFamily C).fp_query⟩

end AmplitudeNorm.ResourceSimulationBlocks
