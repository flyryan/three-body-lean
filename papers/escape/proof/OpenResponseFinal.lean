import OpenResponseNearby

/-! Differentiate the second velocity coefficient after taking the limit. -/
namespace Three.OpenResponse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology OpenRegular TailKernel TailChart TailFlight OpenRay ExitFlight ExitFamily ExitExchange ExitParameters
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {H : Track} {h : Params → Track} {b : Point}


def C (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  deriv (fun t => gap m g v b q h t s) 0

theorem limit (p : Apart v) (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, Tendsto (fun t => divided m g v b q h t s)
      (𝓝[>] (0:ℝ)) (𝓝 (C m g v b q h s)) := by
  filter_upwards [OpenRay.first_rate c g b,late p q,eventually_gt_atTop (1:ℝ)] with s a k e
  have u : Ahead v (X m g v b q h 0 s) := by rwa [X_zero]
  have y : AnalyticAt ℝ (fun t => gap m g v b q h t s) 0 :=
    ExitResponse.subtract (rate_an c g b e) (position_an c g b e)
      (U m v g) (smooth p u m g)
  have z := y.differentiableAt.hasDerivAt.tendsto_slope_zero_right
  have f : gap m g v b q h 0 s = 0 := sub_eq_zero.mpr a
  simp only [zero_add,f,sub_zero] at z
  exact z

theorem change_rate (p : Apart v) (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt (C m g v b q h)
      (integrand m g v b q h 0 s) s := by
  apply ExitExchange.tail (D:=integrand m g v b q h) (limit p c g b)
  · filter_upwards [late p q,eventually_gt_atTop (1:ℝ)] with s u e
    exact local_rate c p e u g b
  · filter_upwards [late p q,eventually_gt_atTop (1:ℝ)] with s u e
    exact joint c p e u g b

theorem correction (p : Apart v) (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt (C m g v b q h)
      (OpenRegular.field m v g (ExitLine.line s v q,U m v g (ExitLine.line s v q))) s := by
  filter_upwards [change_rate p c g b,OpenRay.first_rate c g b] with s r e
  rw [field_eq,e,X_zero] at r
  exact r

end
end Three.OpenResponse
