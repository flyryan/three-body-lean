import TailPairInput

/-! Analytic coordinates for the scaled position and the ordinary elapsed velocity. -/
namespace Three.TailPair
noncomputable section
open RealPhase TailKernel TailChart TailFlight PathForce Filter Topology
variable {m : Data} {a b : Point} {k T s : ℝ} {H : Track}

def wrap (m : Data) (k : ℝ) (a b : Point) (f : Params → Track) (x : XY) : State :=
  let H := f (param m k a b x)
  (a + view H 1, a - (k*z x) • A m a - (2*k*z x) • M (R m a H) 1)

variable {f : Params → Track}

theorem wrap_zero (p : TailChart.Branch m a 0 f) (k : ℝ) (b : Point) :
    wrap m k a b f 0=(a,a) := by
  have e : view (0:Track) 1=0 := rfl
  simp [wrap,param_zero,p.initial,drive_zero,z_zero,e]

theorem wrap_an (p : TailChart.Branch m a 0 f) (d : Apart a) (k : ℝ) (b : Point) :
    AnalyticAt ℝ (wrap m k a b f) 0 := by
  have v := p.analytic.comp_of_eq (param_an m k a b) (param_zero m k a b)
  have c : AnalyticAt ℝ (fun _ : XY => a) 0 := analyticAt_const
  have g : AnalyticAt ℝ (fun _ : XY => A m a) 0 := analyticAt_const
  have j : AnalyticAt ℝ (fun _ : XY => k) 0 := analyticAt_const
  have l : AnalyticAt ℝ (fun _ : XY => 2*k) 0 := analyticAt_const
  have h : Safe (state a ((f ∘ param m k a b) 0)) := by
    rw [Function.comp_apply,param_zero,p.initial]
    exact (free_zero d).safe m
  have t := M_at (R_an m c v d h) (1:J)
  exact (c.add (PathForce.observe v 1)).prod
    ((c.sub ((j.mul z_an).smul g)).sub ((l.mul z_an).smul t))

theorem scaled (a : Point) (H : Track) (t : J) :
    view (state a H) t = a + view (scale H t) 1 := by
  rw [TailChart.line,scale_value,mul_one]

theorem end_eval (p : TailChart.Branch m a 0 f) (u : Sol m k a (alter m k a b s) H) :
    ∀ᶠ T in atTop, wrap m k a b f (input s T) =
      (view (state a H) (spot T),vel m k a H T) := by
  filter_upwards [spot_limit.eventually (u.agree p), eventually_gt_atTop (0:ℝ)] with t h ht
  have h' : -3 < t := by linarith
  have v : M (R m a H) (clock t) = clock t ^ 2 • M (R m a (scale H (spot t))) 1 := by
    have g := u.moment_scale (spot t)
    rw [spot_value h'] at g
    exact g
  simp only [wrap, match_input m k a b s ht, ←h, z_input s ht, scaled a H,
    vel, v, smul_smul]

theorem unshifted (m : Data) (k : ℝ) (a b : Point) : alter m k a b 0=b := by simp [alter]

theorem end_zero (p : TailChart.Branch m a 0 f) (u : Sol m k a b H) :
    ∀ᶠ T in atTop, wrap m k a b f (input 0 T) =
      (view (state a H) (spot T),vel m k a H T) :=
  end_eval p (by rw [unshifted];exact u)

end
end Three.TailPair
