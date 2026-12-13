module

public import ThreeBody.SpatialTransportSpread
public import ThreeBody.SpatialTransportWide
public import ThreeBody.SpatialTransportDistant
public import ThreeBody.SpatialTransportSharp

/-! # Explicit maximum differences between any two trajectories in each study -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

set_option maxHeartbeats 8000000 in
theorem wide_spread : ∀ i, Precision wideMarks widePorts
    (154/10^7) (67/10^6) (58/10^6) (2/1000) i := by
  decide +kernel

theorem wide_fifth : Precision wideMarks widePorts
    (16/10^10) (69/10^10) (39/10^9) (84/10^8) ⟨4,by decide⟩ := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem sharp_spread : ∀ i, Precision sharpMarks sharpPorts
    (2/10^34) (2/10^34) (2/10^34) (2/10^30) i := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem distant_spread : ∀ i, Precision distantMarks distantPorts
    (86/10^10) (43/10^9) (12/10^7) (49/10^7) i := by
  decide +kernel

theorem distant_ninth : Precision distantMarks distantPorts
    (92/10^18) (26/10^17) (11/10^17) (15/10^14) ⟨8,by decide⟩ := by
  decide +kernel

end Newton.Family

end ThreeBody.Space
