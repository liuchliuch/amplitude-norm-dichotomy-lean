import AmplitudeNorm.CoherentControlRecoveryPairedColumns
import AmplitudeNorm.CoherentControlRecoveryUnaryPins

/-! The finite-Q contradiction is closed using actual dagger-library unary
preparations. Opposite rays are literal pinned columns of the same circuit;
there is no physical input-frame assumption or product-preserver surrogate. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CompactUnary

/-- Under the finite-Q case assumption, every nonzero actual dagger unary
preparation has an actual dagger orthogonal companion. Both states lie in
the original forward rectangular closure by the established dagger theorem. -/
theorem finiteQ_dagger_preparation_orthogonal {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (T : Gadget (DaggerLibrary.library G) 0 1) (hT : T.matrix ≠ 0) :
    OrthogonalClosureState G T.matrix := by
  rcases T with ⟨w,C,ip,op,x,f⟩
  cases w with
  | zero => exact Fin.elim0 (op 0)
  | succ n =>
    let j : Fin (n+1) := op 0
    let s : Bits n := ((splitAt j).symm f).2
    have hC : C.eval ∈ rectangularClosure G (n+1) (n+1) := by
      simpa only [FilteredCircuitProbabilities.circuitGadget_matrix] using
        rectangular_dagger_gadget_mem (FilteredCircuitProbabilities.circuitGadget C)
    obtain ⟨y,t,hwt,ho⟩ := coherent_finiteQ_paired_slices hfilter hcoh hf C.eval
      (CircuitUnitarity.circuit_right_unitary C) hC j x s
    let W := unaryColumnGadget C j y t
    have hW : W.matrix ≠ 0 := by
      intro hz
      apply hwt
      funext a
      have he := congrArg (fun M : UnaryState => M (fun _ => a) Fin.elim0) hz
      simpa only [W,unaryColumnGadget_matrix,Matrix.zero_apply,Pi.zero_apply] using he
    refine ⟨rectangular_dagger_gadget_mem _,hT,W.matrix,
      rectangular_dagger_gadget_mem W,hW,?_⟩
    ext z z'
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,unary_sum,
      unaryGadget_matrix_as_slice,W,unaryColumnGadget_matrix,Matrix.zero_apply]
    simpa only [Fintype.sum_bool,add_comm,j,s] using ho

/-- Original coherent-control bootstrap: a unary filter and forward coherence
force infinitely many orthogonally available unary rays. All finite-Q cases,
physical boundary grids, output frames and positive supports are discharged. -/
theorem filter_coherence_infinite_orthogonal_rays {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    (orthogonalRaySet G).Infinite := by
  by_contra hn
  have hf : (orthogonalRaySet G).Finite := Set.not_infinite.mp hn
  obtain ⟨F,hd,hne,_⟩ := filter_coherence_infinite_actual_dagger_rays hfilter hcoh
  have hinj : Function.Injective (fun n => ProjectiveGrid.chart (coordinates (F n).matrix)) := by
    intro m n he
    by_contra hmn
    exact ProjectiveGrid.chart_ne_of_distinct _ _ (hd hmn) he
  apply (Set.infinite_range_of_injective hinj).not_finite
  apply hf.subset
  rintro q ⟨n,rfl⟩
  exact ⟨(F n).matrix,finiteQ_dagger_preparation_orthogonal hfilter hcoh hf (F n) (hne n),rfl⟩

end AmplitudeNorm.CoherentControlRecovery
