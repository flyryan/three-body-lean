import ExitClockVelocity

/-! A chart address identifies the entire position and velocity pair. -/
namespace Three.ExitClock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ExitFlight ExitInput
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {d : ℝ}


lemma vel_eq (n : g≠0) (e : 4<s)
    (p : Sol m (g*t) v (offset m v δ+t • b) H)
    (l : scale H (spot (s-4)) = h (data m (g*t) v (offset m v δ+t • b) (spot (s-4)))) :
    vel m (g*t) v H (s-4) = speed m g v b h (address g δ s t) := by
  have r:=p.moment_scale (spot (s-4))
  rw [spot_value (by linarith : -3<s-4)] at r
  rw [vel,speed,data_eq m v b n e,←l,r,smul_smul,clk e]
  simp only [address]
  rw [show g*t*(1/s)=g*(t/s) by ring,show 2*(g*t)*(1/s)=2*g*(t/s) by ring]

theorem read (n : g≠0) (e : 4<s)
    (p : Sol m (g*t) v (offset m v δ+t • b) H)
    (l : scale H (spot (s-4)) = h (data m (g*t) v (offset m v δ+t • b) (spot (s-4))))
    (d : ℝ) :
    (d • (t⁻¹ • pos m (g*t) v (offset m v δ+t • b) H (s-4)),vel m (g*t) v H (s-4)) =
      chart m g v b h d (address g δ s t) := by
  rw [chart,ExitCone.raw,vel_eq n e p l,pos_spot p (by linarith),sub_add_cancel,
    TailPair.scaled,ExitLog.value,data_eq m v b n e,←l]
  simp only [smul_smul,address]
  rw [show d*(t⁻¹*s)=(t/s)⁻¹*d by rw [inv_div,div_eq_mul_inv];ring]

def holds (m : Data) (g : ℝ) (v b : Point) (H : Track) (d : ℝ) (P : Phase) :=
  ∀ᶠ T in atTop,RealPhase.observe (d • pos m g v b H T,vel m g v H T) P=0

lemma curve (e : TailChart.Branch m v 0 h) (n : g≠0) (p : Sol m g v b H)
    (l : holds m g v b H d P) :
    ∀ᶠ t in atTop,RealPhase.observe (chart m g v b h d (LogShear.sample t 0)) P=0 := by
  have r := ExitInput.shift.comp Real.tendsto_exp_atTop
  have a := (spot_limit.comp r).eventually (p.agree e)
  filter_upwards [r.eventually l,a,Real.tendsto_exp_atTop.eventually (eventually_gt_atTop 4)]
    with t y j u
  have b₀ : offset m v 0+(1:ℝ) • b=b := by simp [offset]
  have x:=read (t:=1) (δ:=0) (m:=m) (v:=v) (b:=b) (h:=h) (H:=H) n u
    (by rw [b₀,mul_one];exact p) (by rw [b₀,mul_one];exact j) d
  rw [b₀,mul_one,ExitInput.ordinary,inv_one,one_smul] at x
  rw [←x]
  exact y

end
end Three.ExitClock
