import TwinChangeField

/-! Differentiate the coefficient in the clock and identify its directional form. -/
namespace Three.TwinChange
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily ExitExchange ExitParameters
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} 


theorem derivative (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt (value m g v b q h) (slope m g v b q s) s := by
  apply ExitExchange.tail (D:=rhs m g v b q h) (read c p g b)
  · filter_upwards [eventually_gt_atTop (1:ℝ),OpenRay.late p q] with s e w
    filter_upwards [OpenResponse.local_rate c p e w g b,
      OpenResponse.local_rate c p e w g 0] with z j k
    exact (j.sub k).const_smul z.1⁻¹
  filter_upwards [eventually_gt_atTop (1:ℝ),OpenRay.late p q] with s e w
  exact joint c p g b e w

theorem direction (p : Apart v) (g : ℝ) (b : Point)
    (w : Ahead v (ExitLine.line s v q)) (L : Point →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ =>
      let X := ExitLine.line s v q + t • b
      L (OpenRegular.field m v g (X,U m v g X))) (L (slope m g v b q s)) 0 := by
  let x := fun t : ℝ => ExitLine.line s v q + t • b
  have y : HasDerivAt x b 0 := by
    simpa [x] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add (ExitLine.line s v q)
  have z : x 0 = ExitLine.line s v q := by simp [x]
  have k : Ahead v (x 0) := by rwa [z]
  have u := y.prodMk (OpenImpulse.derivative p k y m g)
  have j := ExitAngle.read ((strict p k m g (U m v g (x 0))).hasFDerivAt.comp_hasDerivAt 0 u) L
  simp only [Function.comp_apply,z] at j
  exact j

end
end Three.TwinChange
