import Counting.CookLevin.Reduction
import Counting.Bridge.CountingCookLevin

/-!
# Imported finite-machine counting foundation

This is an independently rebuilt, byte-preserving copy of the existing
CountingLib production proof dependency. Its genuine polynomial-time machines
and #P-to-NOR compiler do not establish a reduction to quantum amplitudes.
The amplitude reduction is established by the parent project; see
`docs/formalization.md` for the statement and machine conventions.
-/
namespace AmplitudeNorm.Complexity

abbrev CountingFunction := List Bool → ℕ

def IsSharpP (f : CountingFunction) : Prop :=
  Counting.Complexity.InSharpP (Computability.encodingList Bool) f

/-- Exact imported endpoint, with the original machine semantics and encodings. -/
theorem sharpP_to_nor {f : CountingFunction} (hf : IsSharpP f) :
    Counting.Complexity.ParsimoniousReduces (Computability.encodingList Bool)
      Counting.CookLevin.Instance.encoding.toFinEncoding f
      Counting.CookLevin.Instance.count :=
  Counting.CookLevin.sharpP_reduces hf

end AmplitudeNorm.Complexity
