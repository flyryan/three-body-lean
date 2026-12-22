import OpenPortalChart

/-! Apply the chart sufficiently far along every free ray. -/
namespace Three.OpenPortal
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle}


theorem charts (p : Apart v) (m : Data) (q : Point) :
    ∀ᶠ s in atTop, Nonempty (Portal m 1 (ExitLine.line s v q,v)) := by
  have h : Tendsto (fun s : ℝ => s-4) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a+4)] with s e
    exact le_sub_iff_add_le.mpr e
  filter_upwards [h.eventually (OpenRay.late p q)] with s e
  apply right_inverse
  have b : base 1 (ExitLine.line s v q,v) = ExitLine.line (s-4) v q := by
    simp only [base,top,one_smul,ExitLine.line,sub_smul]
    abel
  rw [b,top,one_smul]
  exact OpenRay.free p e

def corr (a : Portal m 1 p) (g : ℝ) (u : Bundle) : Point :=
  g • (a.c (u.1,a.W u)).2

theorem smooth (a : Portal m 1 p) (g : ℝ) :
    AnalyticAt ℝ (corr a g) (0,p) := by
  have d : AnalyticAt ℝ (fun u : Bundle => (u.1,a.W u)) (0,p) :=
    analyticAt_fst.prod a.anaW
  have b := a.anaC.comp_of_eq d (by simp only [a.W0])
  have r : AnalyticAt ℝ (fun _ : Bundle => g) (0,p) := analyticAt_const
  exact r.smul (analyticAt_snd.comp b)

end
end Three.OpenPortal
