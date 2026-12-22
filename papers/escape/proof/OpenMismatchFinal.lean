import OpenMismatchRead

/-! The residue has the sign of the difference of the squared endpoint masses. -/
namespace Three.OpenMismatch
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial OpenBend
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


theorem identity (w : Window v) (h : balance v = 0) (e : δ≠0) (m : Data) (g : ℝ) :
    m.m₁*m.m₃*(OpenEqual.spread v δ)^2*
      OpenCross.mixed (OpenWave.columns m v (offset m v δ) g) (linear v) =
    (m.m₁^2 - m.m₃^2) * (ExitColumn.wt v g .x)^2 * speed v .x := by
  have a := OpenEqual.shape w h e m
  have f := cross_read w.apart (a.both .x (by decide)) (forward m δ h) (push_x m g h)
  have k := cross_read w.apart (a.both .y (by decide)) (reverse m δ h) (push_y m g v)
  rw [←show speed v .x = speed v .y from sub_eq_zero.mp h] at k
  change m.m₁*m.m₃*(OpenEqual.spread v δ)^2*
    (term m v (offset m v δ) g .x .y + term m v (offset m v δ) g .y .x) = _
  rw [read_x w.apart,read_y w.apart m g _ h]
  apply mul_left_cancel₀ (mul_ne_zero m.h₁.ne' m.h₃.ne')
  linear_combination (m.m₁^3 * ExitColumn.wt v g .x) * f - (m.m₃^3 * ExitColumn.wt v g .x) * k

theorem excludes (b : m.m₁≠m.m₃) : OpenTest.excludes m := by
  intro v w h g δ f e r
  have k := OpenCross.necessary w.apart (OpenEqual.shape w h e.ne' m)
    (OpenEqual.distinct w h e.ne' b) r
  have a := identity w h e.ne' m g
  have d : m.m₁^2 - m.m₃^2 ≠ 0 :=
    sub_ne_zero.mpr (fun h => b ((sq_eq_sq₀ m.h₁.le m.h₃.le).mp h))
  have t : ExitColumn.wt v g .x ≠ 0 :=
    mul_ne_zero f.ne' (pow_ne_zero _ (inv_ne_zero (w.apart .x)))
  rw [k,mul_zero] at a
  exact mul_ne_zero (mul_ne_zero d (pow_ne_zero 2 t)) (speed_ne w.apart .x) a.symm

end
end Three.OpenMismatch
