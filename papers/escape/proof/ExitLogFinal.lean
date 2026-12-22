import ExitLogAnalytic

/-! A law in the logarithmic reading gives a two-parameter identity. -/
namespace Three.ExitLog
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track} {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {X : ℝ × ℝ → Point}


def anchor (m : Data) (g : ℝ) (v b : Point) (z : ℝ × ℝ) : Params :=
  (g*z.1,v,z.1 • b - (g*z.2) • A m v)

def value (m : Data) (g : ℝ) (v b : Point) (h : Params→Track) (z : ℝ × ℝ) :=
  v+view (h (anchor m g v b z)) 1

lemma regular (e : TailChart.Branch m v 0 h) (g : ℝ) (b : Point) :
    AnalyticAt ℝ (value m g v b h) 0 := by
  have a : AnalyticAt ℝ (anchor m g v b) 0 :=
    (analyticAt_const.mul analyticAt_fst).prod
    (analyticAt_const.prod ((analyticAt_fst.smul analyticAt_const).sub
      ((analyticAt_const.mul analyticAt_snd).smul analyticAt_const)))
  have r : anchor m g v b 0=(0,v,0) := by simp [anchor]
  exact analyticAt_const.add (PathForce.observe (e.analytic.comp_of_eq a r) 1)

def sector (m : Data) (g : ℝ) (v b : Point) (h : Params→Track) (f : MvPolynomial Edge ℝ) :=
  ∀ᶠ z in 𝓝 (0:ℝ×ℝ), z.1≠0 →
    MvPolynomial.eval (ExitVariation.scaled z.1 (value m g v b h z)) f=0

theorem open_up (e : TailChart.Branch m v 0 h)
    (w : ∀ᶠ t in atTop, MvPolynomial.eval (ExitVariation.scaled (Real.exp (-t))
      (value m g v b h (LogShear.sample t 0))) f=0) :
    sector m g v b h f := by
  obtain ⟨F,n,a,l⟩:=cleared (regular e g b) f
  have t₁ (t : ℝ) : (LogShear.sample t 0).1=Real.exp (-t) := by
    simp [LogShear.sample,LogShear.slope,Prod.smul_mk]
  have r : ∀ᶠ t in atTop,F (LogShear.sample t 0)=0 := by
    filter_upwards [w] with t u
    have z : (LogShear.sample t 0).1≠0:=by rw [t₁];exact (Real.exp_pos _).ne'
    rw [l _ z,t₁,u,mul_zero]
  filter_upwards [all a r] with z j p
  have y:=j p
  rw [l _ p] at y
  exact (mul_eq_zero.mp y).resolve_left (pow_ne_zero n p)

end
end Three.ExitLog
