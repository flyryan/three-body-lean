import OpenSecantSlope

/-! The moving-base quotient has the same limit for every family of these launch points. -/
namespace Three.OpenSecant
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart OpenPortal ImpulseSieve ExitPlane
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle} {R : ℝ → Point}


def drift (a : Portal m 1 (x,v)) (g : ℝ) : Point :=
  fderiv ℝ (corr a g) (0,x,v) (g,0,U m v g x)

theorem quotient (a : Portal m 1 (x,v)) (e : Ahead v x)
    (l : Tendsto Q towards (𝓝 x)) (b : Tendsto R towards (𝓝 (U m v g x))) :
    Tendsto (fun t => t⁻¹ • (corr a g (trial v g Q R t) - U m v g (Q t)))
      towards (𝓝 (drift a g)) := by
  have r : Tendsto (rest v Q) towards (𝓝 (0,x,v)) :=
    tendsto_const_nhds.prodMk_nhds (l.prodMk_nhds tendsto_const_nhds)
  have w := ExitDifferential.moving (OpenPortal.smooth a g).hasStrictFDerivAt
    (trial_limit l b v g) r (slope b v Q g)
  apply w.congr'
  filter_upwards [l.eventually (OpenPortal.zero a g e)] with t h
  simp only [rest,h]

theorem second_approx (a : Portal m 1 (x,v)) (e : Ahead v x)
    (l : Tendsto Q towards (𝓝 x)) (b : Tendsto R towards (𝓝 (U m v g x))) :
    Tendsto (fun t => R t - corr a g (trial v g Q R t)) towards (𝓝 0) := by
  have j := (OpenPortal.smooth a g).continuousAt.tendsto.comp (trial_limit l b v g)
  have k : corr a g (0,x,v) = U m v g x := (OpenPortal.zero a g e).self_of_nhds
  have w := b.sub j
  rwa [k,sub_self] at w

end
end Three.OpenSecant
