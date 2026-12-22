import TwinStateFinal

/-! A common lower coefficient leaves an actual third-order difference. -/
namespace Three.TwinChange
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily ExitExchange ExitParameters
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} 


def coefficient (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  ExitDifferential.second (fun t => OpenResponse.gap m g v b q h t s)

def value (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  coefficient m g v b q h s - coefficient m g v 0 q h s

def quotient (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  t⁻¹ • (OpenResponse.divided m g v b q h t s - OpenResponse.divided m g v 0 q h t s)

theorem leading (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, Tendsto (fun t => t⁻¹ •
      (OpenResponse.divided m g v b q h t s - OpenResponse.C m g v b q h s))
      towards (𝓝 (coefficient m g v b q h s)) := by
  filter_upwards [OpenRay.first_rate c g b,OpenRay.late p q,
    eventually_gt_atTop (1:ℝ)] with s r w e
  have u : Ahead v (X m g v b q h 0 s) := by rwa [X_zero]
  have a : AnalyticAt ℝ (fun t => OpenResponse.gap m g v b q h t s) 0 :=
    ExitResponse.subtract (rate_an c g b e) (position_an c g b e)
      (OpenImpulse.U m v g) (OpenRegular.smooth p u m g)
  exact ExitDifferential.extract a (sub_eq_zero.mpr r)

theorem read (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, Tendsto (fun t => quotient m g v b q h t s)
      towards (𝓝 (value m g v b q h s)) := by
  filter_upwards [leading c p g b,leading c p g 0,TwinState.equal c p g b] with s j k w
  rw [w] at j
  apply (j.sub k).congr'
  filter_upwards with t
  rw [quotient,←smul_sub,sub_sub_sub_cancel_right]

theorem small_rate (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, ∀ᶠ t in towards, smallBox t
      (OpenResponse.divided m g v b q h t s - OpenResponse.divided m g v 0 q h t s) := by
  filter_upwards [read c p g b] with s z₀
  filter_upwards [OpenBox.large z₀,self_mem_nhdsWithin] with t k i
  rwa [quotient,smul_inv_smul₀ (show 0<t from i).ne'] at k

end
end Three.TwinChange
