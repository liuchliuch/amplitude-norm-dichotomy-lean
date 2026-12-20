import AmplitudeNorm.MonomialMachine
import AmplitudeNorm.ProductMachine
import AmplitudeNorm.CliffordMachine

/-! Exact amplitude evaluation for the three tractable classes. -/
namespace AmplitudeNorm.EasyClassificationMachine

theorem exactAmplitudeFP (G : Library) (hG : G.IsEasy) : TargetStatement.ExactAmplitudeFP G := by
  rcases hG with h | h | h
  · exact MonomialMachine.exactAmplitudeFP G h
  · exact ProductMachine.exactAmplitudeFP G h
  · exact CliffordMachine.exactAmplitudeFP G h

end AmplitudeNorm.EasyClassificationMachine
