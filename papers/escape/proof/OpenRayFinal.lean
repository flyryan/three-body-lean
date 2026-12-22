import OpenRayDecay

/-! Read the primitive at time zero of the launch chart, and on a perturbed family. -/
namespace Three.OpenRay
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology OpenRegular TailKernel TailChart TailFlight
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point} {H : Track} {h : Params → Track} {b : Point}


lemma free (p : Apart v) (e : Ahead v q) : TailChart.Free v q := by
  intro r
  apply Ahead.apart (v:=v)
  intro i
  change 0 < moment v i (v + (r:ℝ)^2 • q)
  rw [map_add,map_smul,smul_eq_mul]
  change 0 < center v v i + (r:ℝ)^2 * center v q i
  rw [center_self p]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (_root_.sq_nonneg _) (e i).le)

theorem launch (z : LaunchChart.Realizes m 1 (0,(q,v)) (Y,w)) (e : Ahead v q) (g : ℝ) :
    g • w = U m v g q := by
  obtain ⟨H,a,c⟩ := z
  have l : LaunchChart.top 1 (q,v) = v := one_smul ℝ v
  simp only [LaunchChart.base,l] at a
  have b : ExitLine.line 4 v (q - (4:ℝ) • v) = q := by rw [ExitLine.line]; abel
  have f := actual a g (by norm_num : (1:ℝ) < 4) (b.symm ▸ e)
  rw [b] at f
  rw [←f,←show (LaunchChart.correction m 1 (q,v) H).2 = w from congrArg Prod.snd c]
  funext i
  simp only [LaunchChart.correction,l,ExitFlight.rate,TailFlight.vel,sub_self,clock_zero,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem first_rate (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, ExitFamily.W m g v b q h 0 s = U m v g (ExitFamily.X m g v b q h 0 s) := by
  have a : Sol m 0 v q (TailChart.drive m 0 v q) := by
    have e : Sol m 0 v q (h (0,v,q)) := c.solutions.self_of_nhds
    rwa [c.initial] at e
  filter_upwards [late a.1 q,eventually_gt_atTop (1:ℝ)] with s e k
  rw [ExitFamily.W,ExitFamily.start c,ExitFamily.X_zero,actual a g k e]

end
end Three.OpenRay
