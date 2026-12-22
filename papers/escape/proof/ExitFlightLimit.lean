import ExitFlightCorrection

/-! The small-coupling family has a continuous divided difference. -/
namespace Three.ExitFlight
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


def inputs (g : ℝ) (v b q : Point) (t : ℝ) : Params := (g*t,v,q+t • b)

lemma at_zero (g : ℝ) (v b q : Point) : inputs g v b q 0 = (0,v,q) := by
  simp [inputs]

lemma regular (g : ℝ) (v b q : Point) : AnalyticAt ℝ (inputs g v b q) 0 :=
  (analyticAt_const.mul analyticAt_id).prod
    (analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const)))

lemma solution_near (p : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    ∀ᶠ t in 𝓝 (0:ℝ),Sol m (g*t) v (q+t • b) (h (inputs g v b q t)) := by
  have a:=p.solutions
  rw [←at_zero g v b q] at a
  exact (regular g v b q).continuousAt.eventually a

set_option maxHeartbeats 640000 in
lemma limit (p : TailChart.Branch m v q h) (g : ℝ) (b : Point) (a : 1<s) :
    Tendsto (fun t=>change m g v b (h (inputs g v b q t)) s)
      (𝓝[>] (0:ℝ)) (𝓝 (change m g v b (drive m 0 v q) s)) := by
  have z := p.analytic.comp_of_eq (regular g v b q) (at_zero g v b q)
  have l := (solution_near p g b).self_of_nhds
  have c : AnalyticAt ℝ (fun _:ℝ=>v) 0:=analyticAt_const
  have r := R_an m c z l.away l.safe
  have j : -3 < s-4:=by linarith
  have u := (P_at r (index j)).continuousAt
  have w := (M_at r (index j)).continuousAt
  have c₁ (x : ℝ) : ContinuousAt (fun _:ℝ=>x) 0:=continuousAt_const
  have c₂ (x : Point) : ContinuousAt (fun _:ℝ=>x) 0:=continuousAt_const
  have a₁ := u.sub ((c₁ (s-4+4)).smul w)
  have a₂ := (c₂ ((s-4+4) • v+b+(g*(2*Real.log (clock (s-4)))) • A m v)).add
    ((c₁ (2*g)).smul a₁)
  have d : ContinuousAt (fun t=>change m g v b (h (inputs g v b q t)) s) 0 :=
    a₂.sub (c₂ (s • v))
  rw [←p.initial,←at_zero g v b q]
  exact d.continuousWithinAt

end
end Three.ExitFlight
