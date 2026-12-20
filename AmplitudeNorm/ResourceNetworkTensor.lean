import AmplitudeNorm.ResourceNetworkCompose
import AmplitudeNorm.LiveWireNetwork

/-! Genuine raw machines for arbitrary tensor products and fixed boundary
reindexings. These close all constructor cases of finite primitive blocks. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle MonomialMachineLists CircuitTensor

def tensorRaw (r u : Raw) : Raw :=
  (CircuitTensorMachine.parallelRaw r.1 u.1,
    inputs r ++ (inputs u).map (width r+·),
    outputs r ++ (outputs u).map (width r+·))

theorem fp_tensorRaw : FP pairCodec codec (fun q => tensorRaw q.1 q.2) := by
  have hr := fp_fst codec codec
  have hu := fp_snd codec codec
  have hv := ((hr.comp (fp_fst _ _)).pair (hu.comp (fp_fst _ _))).comp CircuitTensorMachine.fp_parallelRaw
  have hm := ListContextMachines.fp_mapWithContext BitEncoding.nat BitEncoding.nat
    BitEncoding.nat (fun q => q.1+q.2) BinaryArithmetic.fp_addition
  have hi := ((hr.comp fp_inputs).pair (((hr.comp fp_width).pair (hu.comp fp_inputs)).comp hm)).comp
    (ListMutationMachines.fp_append BitEncoding.nat)
  have ho := ((hr.comp fp_outputs).pair (((hr.comp fp_width).pair (hu.comp fp_outputs)).comp hm)).comp
    (ListMutationMachines.fp_append BitEncoding.nat)
  exact hv.pair (hi.pair ho)

private theorem ports_raw {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b) :
    List.ofFn (fun j => (GadgetTensor.ports e f j).val) =
      List.ofFn (fun j => (e j).val) ++ (List.ofFn (fun j => (f j).val)).map (a+·) := by
  rw [List.map_ofFn,← List.ofFn_fin_append]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change (GadgetTensor.ports e f (left m n i)).val = _
    rw [GadgetTensor.ports_left]
    simp [left]
  · change (GadgetTensor.ports e f (right m n i)).val = _
    rw [GadgetTensor.ports_right]
    simp [right]

theorem tensorRaw_raw {G : Library} {m n a b : ℕ} (T : Gadget G m n) (U : Gadget G a b) :
    tensorRaw (raw T) (raw U) = raw (GadgetTensor.tensor T U) := by
  let t : Instance G := ⟨T.width,T.circuit,T.initialBits,T.finalBits⟩
  let u : Instance G := ⟨U.width,U.circuit,U.initialBits,U.finalBits⟩
  apply Prod.ext
  · exact (CircuitTensorMachine.parallel_raw t u).symm
  · change (List.ofFn (fun j => (T.inputPorts j).val) ++
        (List.ofFn (fun j => (U.inputPorts j).val)).map (T.width+·),
      List.ofFn (fun j => (T.outputPorts j).val) ++
        (List.ofFn (fun j => (U.outputPorts j).val)).map (T.width+·)) = _
    exact Prod.ext (ports_raw T.inputPorts U.inputPorts).symm (ports_raw T.outputPorts U.outputPorts).symm

def fixedRewire (input output : List ℕ) (r : Raw) : Raw :=
  (r.1,input.map (fun i => lookup (inputs r) i 0),output.map (fun i => lookup (outputs r) i 0))

theorem fp_fixedRewire (input output : List ℕ) : FP codec codec (fixedRewire input output) := by
  have hm := ListContextMachines.fp_mapWithContext BitEncoding.nat.list BitEncoding.nat
    BitEncoding.nat (fun q => lookup q.1 q.2 0) (fp_lookup BitEncoding.nat 0)
  have hi := (fp_inputs.pair (fp_const _ BitEncoding.nat.list input)).comp hm
  have ho := (fp_outputs.pair (fp_const _ BitEncoding.nat.list output)).comp hm
  exact (fp_fst _ _).pair (hi.pair ho)

theorem fixedRewire_raw {G : Library} {m n a b : ℕ} (T : Gadget G m n)
    (input : Fin m ≃ Fin a) (output : Fin n ≃ Fin b) :
    fixedRewire (List.ofFn (fun j => (input.symm j).val))
      (List.ofFn (fun j => (output.symm j).val)) (raw T) =
      raw (LiveWireNetwork.rewire T input output) := by
  simp only [fixedRewire,inputs,outputs,raw,List.map_ofFn,Function.comp_def,lookup_ofFn]
  rfl

end AmplitudeNorm.ResourceNetworkMachine
