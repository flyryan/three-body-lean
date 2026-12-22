import OpenHeightsWidth

/-! Translate on the free line without changing a transverse vector or its height. -/
namespace Three.OpenHeights
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma shift (p : Apart v) (q : Point) (i : Edge) (s : ℝ) :
    liftSq v (ExitLine.line s v q) i = liftSq v q i := by
  apply mul_left_cancel₀ (speed_ne p i)
  rw [←squared p,←squared p,along_impact p]

lemma shift_radial (p : Apart v) (q : Point) (i : Edge) (s : ℝ) :
    radial v (ExitLine.line s v q) i = radial v q i := by
  apply LinearMap.ext
  intro Y
  rw [radial_apply,along_impact p,radial_apply]

lemma quadratic (p : Apart v) (q : Point) (i : Edge) (s : ℝ) :
    radius v q s i ^ 2 = ExitPulse.normSq s (center v q i) (liftSq v q i) := by
  change size v (ExitLine.line s v q) i ^ 2=_
  rw [size_sq,shift p,OpenDirection.along p]
  rfl

lemma ahead (p : Apart v) (q : Point) :
    ∀ᶠ s in atTop,Ahead v (ExitLine.line s v q) := by
  have l (i : Edge) : ∀ᶠ s in atTop,0 < center v (ExitLine.line s v q) i := by
    filter_upwards [eventually_gt_atTop (-center v q i)] with s h
    rw [OpenDirection.along p]
    linarith only [h]
  filter_upwards [l .x,l .y,l .z] with s a b c
  intro i
  cases i <;> assumption

end
end Three.OpenHeights
