import OpenPortalLate

/-! Compare the terminal rate to the first correction at the moving position. -/
namespace Three.OpenPortal
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle}


lemma zero (a : Portal m 1 (x,v)) (g : ℝ) (e : Ahead v x) :
    ∀ᶠ r in 𝓝 x, corr a g (0,r,v) = U m v g r := by
  have t : Tendsto (fun r : Point => ((0,r,v):Bundle)) (𝓝 x) (𝓝 (0,x,v)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [t.eventually a.points, OpenRegular.stable e] with r j f
  obtain ⟨b,u⟩ := j
  change a.W (0,r,v) + (0:ℝ) • _ = (r,v) at u
  rw [zero_smul,add_zero] at u
  change Realizes m 1 (0,a.W (0,r,v)) (a.c (0,a.W (0,r,v))) at b
  rw [u] at b
  unfold corr
  rw [u]
  exact OpenRay.launch b f g

lemma rate_eq (a : Portal m 1 p) (g : ℝ) :
    ∀ᶠ u in 𝓝 ((0,p):Bundle), ∀ t : ℝ, u.1=g*t →
      (a.W u).2 = u.2.2 - t • corr a g u := by
  filter_upwards [a.points] with u j t e
  apply eq_sub_iff_add_eq.mpr
  have b := congrArg Prod.snd j.2
  change (a.W u).2 + u.1 • (a.c (u.1,a.W u)).2 = u.2.2 at b
  unfold corr
  rw [smul_smul,mul_comm t,←e]
  exact b

end
end Three.OpenPortal
