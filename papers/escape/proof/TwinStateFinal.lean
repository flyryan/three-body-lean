import TwinStatePair

/-! Both rate remainders have the same constant term. -/
namespace Three.TwinState
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily ExitExchange ExitParameters
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {α : Type} {l : Filter α} {u τ : α → ℝ}


theorem rate_zero (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point)
    (e : 1<s) (w : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun t => OpenResponse.divided m g v b q h t s -
      OpenResponse.divided m g v 0 q h t s) towards (𝓝 0) := by
  have j : Tendsto (fun t => t) towards towards := tendsto_id
  have d : Tendsto (fun _ : ℝ => s) towards (𝓝 s) := tendsto_const_nhds
  have a := (continuous_fst.tendsto _).comp (limit c g b j d e w)
  have k := (continuous_fst.tendsto _).comp (limit c g 0 j d e w)
  have r := ExitDifferential.moving (OpenRegular.smooth p w m g).hasStrictFDerivAt
    a k (position c g b j d e)
  rw [OpenRegular.derivative p w] at r
  have z := (TwinTrack.rate c p g b j d e w).sub r
  rw [sub_self] at z
  apply z.congr'
  filter_upwards with t
  simp only [ExitIncrement.pair,OpenResponse.divided,OpenResponse.gap,smul_sub]
  abel

theorem equal (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, OpenResponse.C m g v b q h s = OpenResponse.C m g v 0 q h s := by
  filter_upwards [OpenResponse.limit p c g b,OpenResponse.limit p c g 0,
    eventually_gt_atTop (1:ℝ),OpenRay.late p q] with s u t e w
  exact sub_eq_zero.mp (tendsto_nhds_unique (u.sub t) (rate_zero c p g b e w))

end
end Three.TwinState
