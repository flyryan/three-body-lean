import PoleChartData

/-! The chart is open and contains the whole limiting ellipse. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


lemma bivA (z : State) : AnalyticAt ℝ biv z := vector (xA z) (vA z)
lemma CA (z : State) : AnalyticAt ℝ p.C z :=
  analyticAt_const.sub ((show AnalyticAt ℝ (fun _ => p.μ) z from analyticAt_const).smul (bivA z))
lemma nA (z : State) : AnalyticAt ℝ p.n z := vector (p.CA z) (NA z)
lemma squareA (z : State) : AnalyticAt ℝ p.N z := scalar (p.nA z) (p.nA z)

variable {p} {z : State}

lemma energyA (k : z ∈ p.O) : AnalyticAt ℝ p.e z :=
  analyticAt_const.mul (((scalar (vA z) (vA z)).div analyticAt_const two_ne_zero).sub
    (analyticAt_const.div (norm (xA z) (valid k)) (length_pos (valid k)).ne'))

lemma tangentA (k : z ∈ p.O) : AnalyticAt ℝ p.tangent z :=
  ((analyticAt_const.mul (p.squareA z)).inv (mul_pos p.ν_pos (N_pos k)).ne').smul
    (vector (p.CA z) (p.nA z))

theorem isOpen (p : Site) : IsOpen p.O := by
  refine isOpen_iff_mem_nhds.mpr fun z k => ?_
  have d := (energyA k).continuousAt
  filter_upwards [(bivA z).continuousAt.eventually_ne k.1,
    (p.nA z).continuousAt.eventually_ne k.2.1, d.eventually (gt_mem_nhds k.2.2.1),
    d.eventually (gt_mem_nhds k.2.2.2)] with _ a b c d using ⟨a,b,c,d⟩

theorem stable (k : z ∈ p.O) {u : State} (s : Same p.κ z u) :
    p.e u = p.e z ∧ p.n u = p.n z ∧ u ∈ p.O := by
  have a : p.e u = p.e z := by rw [e,e,s.energy]
  have b : p.n u = p.n z := by rw [n,n,C,C,s.angle,s.extra]
  exact ⟨a,b,by simpa only [O,Set.mem_ofPred_eq,s.angle,b,a] using k⟩

end Site

end
end Three.PoleChart
