import NormalChartMetric

/-! Nonzero transverse width and separated centers for the Newtonian offset. -/
namespace Three.NormalChart
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} 

lemma Shape.separation (p : Shape v x l k) (w : Window v) :
    (center v x .x-center v x .z)*speed v .x= -2*k*side v := by
  rw [p.last_center w,sub_mul,center,div_mul_cancel₀ _ (speed_ne w.apart .x),
    ExitPlane.cov,p.first,dot_add,dot_mul,dot_mul,end_x]
  change l*speed v .x + _ - _ = _
  rw [←NormalAxis.total]
  ring

theorem distinct (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0) (d : δ≠0) :
    center v (offset m v δ) .x ≠ center v (offset m v δ) .z := by
  apply sub_ne_zero.mp
  have a := (initial e h δ).separation w
  have t : (center v (offset m v δ) .x-center v (offset m v δ) .z)*speed v .x ≠ 0 := by
    rw [a]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (mul_ne_zero m.h₁.ne' (OpenEqual.gap_ne w d)))
      (side_pos w h).ne'
  exact left_ne_zero_of_mul t

theorem height (m : Data) (w : Window v) (h : balance v=0) (d : δ≠0) :
    0<liftSq v (offset m v δ) .x :=
  OpenHeights.height w.apart ((OpenEqual.shape w h d m).both .x (by decide))
end
end Three.NormalChart
