import MixedReadForm

/-! The scalar vanishes identically on a neighborhood in the zero slice. -/
namespace Three.MixedRead
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow 
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} 


lemma input_zero (m : Data) (v x z : Point) (g : ℝ) :
    input m v g (0,x,z)=(0,x,v) := by
  simp only [input,mul_zero,zero_smul,add_zero]

lemma input_smooth (p : Apart v) (k : Ahead v x) (m : Data) (g : ℝ) :
    AnalyticAt ℝ (input m v g) (0,x,0) := by
  have a : AnalyticAt ℝ (fun u : Bundle => u.2.1) (0,x,0) :=
    analyticAt_fst.comp analyticAt_snd
  have b : AnalyticAt ℝ (fun u : Bundle => u.2.2) (0,x,0) :=
    analyticAt_snd.comp analyticAt_snd
  have c := (OpenRegular.smooth p k m g).comp a
  have j : AnalyticAt ℝ (fun u : Bundle => g*u.1) (0,x,0) :=
    analyticAt_const.mul analyticAt_fst
  exact j.prod (a.prod (analyticAt_const.add (analyticAt_fst.smul (c.add b))))

theorem smooth (p : Apart v) (k : Ahead v x) (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v) :
    AnalyticAt ℝ (signal a g B) (0,x,0) := by
  have f : AnalyticAt ℝ (fun u : Bundle => u.2.1) (0,x,0) :=
    analyticAt_fst.comp analyticAt_snd
  have z : AnalyticAt ℝ (fun u : Bundle => u.2.2) (0,x,0) :=
    analyticAt_snd.comp analyticAt_snd
  have c := (OpenRegular.smooth p k m g).comp_of_eq f rfl
  have e : AnalyticAt ℝ (error a g) (0,x,0) :=
    ((OpenPortal.smooth a g).comp_of_eq (input_smooth p k m g)
      (input_zero m v x 0 g)).sub c
  exact ((B.linear.toContinuousLinearMap.analyticAt _).comp e).sub
    (analyticAt_fst.mul ((B.smooth _).comp (z.sub e)))

theorem zero (k : Ahead v x) (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v) :
    ∀ᶠ y : State in 𝓝 (x,0), signal a g B (0,y)=0 := by
  filter_upwards [continuousAt_fst.eventually (OpenPortal.zero a g k)] with y j
  have h : error a g (0,y) = 0 := by
    change corr a g (input m v g (0,y.1,y.2)) - _ = _
    rw [input_zero]
    exact sub_eq_zero.mpr j
  simp only [signal,h,map_zero,zero_mul,sub_zero]

end
end Three.MixedRead
