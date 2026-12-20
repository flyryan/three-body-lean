import PoleClockField
import PoleClockQuotient

/-! The first coefficient of a differentiated quotient along the limiting Kepler orbit. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Field
variable {A : Field E} {x : E} {H J : ℝ × E → ℝ} {n : ℕ}


omit [NormedSpace ℝ E] in
theorem at_origin (x : E) :
    Tendsto (fun s : ℝ => (s,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
  (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ)) tendsto_id).prodMk_nhds
    tendsto_const_nhds

theorem act_limit (k : x ∈ A.O) (h : AnalyticAt ℝ H (0,x)) :
    Tendsto (fun s : ℝ => A.act H (s,x)) (𝓝[>] 0) (𝓝 (slope A.K (front H) x)) := by
  have t := at_origin x
  have r := (A.ca _ k).tendsto.comp t
  have b := (A.cb _ k).tendsto.comp t
  have a : Tendsto (fun s : ℝ => A.flow (s,x)) (𝓝[>] 0) (𝓝 (A.flow (0,x))) := by
    have l := (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
    exact (l.neg.mul r).prodMk_nhds ((tendsto_const_nhds (x:=A.K x)).add (l.smul b))
  rw [←A.at_zero h]
  have w : ContinuousWithinAt (fun s => fderiv ℝ H (s,x)) (Set.Ioi 0) 0 :=
    h.fderiv.continuousAt.tendsto.comp t
  have g : ContinuousWithinAt (fun s => A.flow (s,x)) (Set.Ioi 0) 0 := a
  exact w.clm_apply g

theorem next_limit (k : x ∈ A.O) (h : AnalyticAt ℝ H (0,x)) (j : AnalyticAt ℝ J (0,x))
    (p : H =ᶠ[𝓝 ((0:ℝ),x)] fun w => front H w.2 + w.1 * J w) :
    Tendsto (fun s : ℝ => (A.act H (s,x) - slope A.K (front H) x) / s)
      (𝓝[>] 0) (𝓝 (slope A.K (front J) x)) := by
  have t := at_origin x
  have b := ((fderiv ℝ (front H) x).continuous.continuousAt.tendsto.comp
    ((A.cb _ k).tendsto.comp t))
  have r := b.sub (((A.ca _ k).tendsto.comp t).mul (j.continuousAt.tendsto.comp t))
  have l : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have v := (act_limit k j).add (l.mul r)
  rw [zero_mul,add_zero] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,t.eventually p.eventuallyEq_nhds,
    t.eventually j.eventually_analyticAt] with s d b c
  change 0 < s at d
  rw [A.advance b (front_at h).differentiableAt c.differentiableAt]
  simp only [Function.comp_apply]
  field_simp
  ring

end Field

end
end Three.PoleClock
