import AmplitudeNorm.ProductMachineWordBounds
import PlanarHom.RestrictedListFoldMachines

noncomputable section
namespace AmplitudeNorm.ProductMachineFold
open PlanarHom Complexity MachineComposition
open ProductMachineTransition ProductMachineRaw ProductMachineWordTrace ProductMachineWordBounds
open RelationalOracle
variable (G : Library) (D : ProductMachineFieldSemantics.LocalData G)

def Base (s : State G) : Prop := ScalarTraced G D 0 s.1 ∧ ∀ v ∈ s.2, Traced G D 0 v
abbrev Input := {q : State G × List RawGate // Base G D q.1}
def inputEncoding := ((stateEncoding G).prod rawGateCodec.list).restrict (fun q => Base G D q.1)
def prefixBound : Polynomial ℕ :=
  Polynomial.C 2 * scalarBound G D +
    (Polynomial.C 2 * vectorBound G D + Polynomial.C 3) * Polynomial.X + Polynomial.C 2

theorem prefix_size (q : Input G D) (i : ℕ) :
    ((stateEncoding G).encode (run G D (q.val.2.take i) q.val.1)).length ≤
      (prefixBound G D).eval ((inputEncoding G D).encode q).length := by
  let N := ((inputEncoding G D).encode q).length
  have hn : q.val.2.length ≤ N := by
    have hh := BitEncoding.list_length_le rawGateCodec q.val.2
    change _ ≤ (((stateEncoding G).prod rawGateCodec.list).encode q.val).length
    rw [BitEncoding.prod_length]
    omega
  have hx : q.val.1.2.length ≤ N := by
    have hh := BitEncoding.list_length_le (vecEncoding G) q.val.1.2
    change _ ≤ (((stateEncoding G).prod rawGateCodec.list).encode q.val).length
    rw [BitEncoding.prod_length]
    change _ ≤ 2 * ((G.fieldEncoding.prod (vecEncoding G).list).encode q.val.1).length + _ + 1
    rw [BitEncoding.prod_length]
    omega
  have hk : (q.val.2.take i).length ≤ N := (by simp only [List.length_take]; omega)
  have ht := run_traced G D (q.val.2.take i) q.val.1 q.property.2
  have hs := run_scalarTraced G D (q.val.2.take i) q.val.1 q.property.1
  simp only [Nat.zero_add] at ht hs
  have hscalar := (scalarTraced_length G D _ hs).trans (natPolynomial_monotone _ hk)
  dsimp only at hscalar
  have hvec := CoefficientListHeights.list_encoding_length_le (vecEncoding G)
    (run G D (q.val.2.take i) q.val.1).2 ((vectorBound G D).eval N)
    (fun v hv => (traced_length G D v (ht v hv)).trans (natPolynomial_monotone _ hk))
  rw [run_length] at hvec
  change ((G.fieldEncoding.prod (vecEncoding G).list).encode _).length ≤ _
  rw [BitEncoding.prod_length]
  simp only [prefixBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change _ ≤ 2 * (scalarBound G D).eval N + (2 * (vectorBound G D).eval N + 3) * N + 2
  have hm := Nat.mul_le_mul_left (2 * (vectorBound G D).eval N + 3) hx
  omega

/-- Actual variable-length TM2 fold, restricted only to starts constructed from
fixed computational basis vectors. Its input words remain the original pair code. -/
theorem fp_run : FP (inputEncoding G D) (stateEncoding G)
    (fun q => run G D q.val.2 q.val.1) := by
  exact ⟨ListFoldMachines.computerOn (inputEncoding G D) rawGateCodec (stateEncoding G)
    (step G D) (fun q => q.val.1) (fun q => q.val.2) (fun _ => rfl)
    (Classical.choice (fp_step G D)) (prefixBound G D) (fun q i _ => prefix_size G D q i)⟩

end AmplitudeNorm.ProductMachineFold
