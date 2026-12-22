import OpenCrossSigns

/-! An algebraic primitive forces the mixed derivative to cancel. -/
namespace Three.OpenCross
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenRadial ExitAlphabet OpenWave
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


theorem necessary (p : Apart v) (a : Shape v (offset m v δ))
    (d : center v (offset m v δ) .x ≠ center v (offset m v δ) .y)
    (h : OpenTest.primitive (OpenTest.response m v g δ)) :
    mixed (OpenWave.columns m v (offset m v δ) g) (OpenReading.linear v) = 0 := by
  apply vanishing
  exact OpenTail.radial d (OpenHeights.pair p a.both)
    (OpenHeights.linear p a.axial) (OpenWave.reading p a g) h

end
end Three.OpenCross
