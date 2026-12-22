import ExitConeFinal

/-! The normalized velocity uses the same logarithmic anchor as position. -/
namespace Three.ExitClock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ExitFlight ExitInput
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {d : ℝ}


def speed (m : Data) (g : ℝ) (v b : Point) (h : Params → Track) (x : XY) :=
  v - (g * x.1) • PathForce.A m v -
    (2*g*x.1) • TailKernel.M (R m v (h (ExitLog.anchor m g v b x))) 1

lemma start (m : Data) (g : ℝ) (v b : Point) : ExitLog.anchor m g v b 0=(0,v,0) := by
  simp [ExitLog.anchor]

lemma origin (e : TailChart.Branch m v 0 h) (g : ℝ) (b : Point) :
    ExitLog.value m g v b h 0 = v := by
  have z : view (0:Track) 1=0 := rfl
  rw [ExitLog.value,start,e.initial,drive_zero,z,add_zero]

lemma analytic (e : TailChart.Branch m v 0 h) (p : Apart v) (g : ℝ) (b : Point) :
    AnalyticAt ℝ (speed m g v b h) 0 := by
  have a : AnalyticAt ℝ (ExitLog.anchor m g v b) 0 :=
    (analyticAt_const.mul analyticAt_fst).prod
    (analyticAt_const.prod ((analyticAt_fst.smul analyticAt_const).sub
      ((analyticAt_const.mul analyticAt_snd).smul analyticAt_const)))
  have l:=e.analytic.comp_of_eq a (start m g v b)
  have c : AnalyticAt ℝ (fun _ : XY => v) 0 := analyticAt_const
  have r : Safe (state v ((h ∘ ExitLog.anchor m g v b) 0)) := by
    rw [Function.comp_apply,start,e.initial]
    exact (free_zero p).safe m
  have w := M_at (R_an m c l p r) (1:J)
  have a₁ : AnalyticAt ℝ (fun z : XY=>g*z.1) 0 := analyticAt_const.mul analyticAt_fst
  have a₂ : AnalyticAt ℝ (fun z : XY=>2*g*z.1) 0 := analyticAt_const.mul analyticAt_fst
  exact (c.sub (a₁.smul analyticAt_const)).sub (a₂.smul w)

def chart (m : Data) (g : ℝ) (v b : Point) (h : Params → Track) (d : ℝ) :=
  ExitCone.raw (fun z=>d • ExitLog.value m g v b h z) (speed m g v b h)

theorem sector (e : TailChart.Branch m v 0 h) (p : Apart v) (u : 0<d)
    (l : ∀ᶠ t in atTop, RealPhase.observe (chart m g v b h d (LogShear.sample t 0)) P=0) :
    ∀ᶠ z in 𝓝 (0:XY),0<z.1 → RealPhase.observe (chart m g v b h d z) P=0 := by
  have a : AnalyticAt ℝ (fun z=>d • ExitLog.value m g v b h z) (0:XY) :=
    (show AnalyticAt ℝ (fun _ : XY=>d) 0 from analyticAt_const).smul (ExitLog.regular e g b)
  have y : Apart (d • ExitLog.value m g v b h 0) := by
    rw [origin e]
    exact apart_smul u.ne' p
  exact ExitCone.phase a (analytic e p g b) y l

end
end Three.ExitClock
