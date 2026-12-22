import ExitResponseCoefficient

/-! Taking the limit preserves the derivative for each sufficiently late date. -/
namespace Three.ExitResponse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


theorem change_rate (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt (C m g v b (offset m v δ) h)
      (integrand m g v b (offset m v δ) h 0 s) s := by
  apply ExitExchange.tail (D:=integrand m g v b (offset m v δ) h) (limit p d c g b)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
    exact local_rate c p e (regular_line p m d s) g b
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
    exact joint c p e (regular_line p m d s) g b

theorem track (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ExitView.tracks (table m v (offset m v δ) g) (radius v (offset m v δ))
      (center v (offset m v δ))
      (ExitFlight.change m g v b (TailChart.drive m 0 v (offset m v δ)))
      (C m g v b (offset m v δ) h) := by
  intro L
  constructor
  · filter_upwards [ExitFamily.displacement p d m g b] with s u
    exact ExitAngle.read u L
  · filter_upwards [change_rate p d c g b, ExitFamily.base p d c g b] with s u z
    rw [z.2] at u
    exact ExitAngle.read u L

end
end Three.ExitResponse
