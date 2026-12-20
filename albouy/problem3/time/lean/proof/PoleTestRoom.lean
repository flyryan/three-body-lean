import PoleTestRead

/-! A local section gives an open image for the eight measurements. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse


lemma plain_cont (b : Box) : ContinuousAt plain b := by
  unfold plain
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ continuousAt_const)
  · refine continuousAt_pi.mpr fun i => ?_
    fin_cases i <;> exact (continuous_apply _).continuousAt
  · refine continuousAt_pi.mpr fun i => ?_
    fin_cases i <;> exact (continuous_apply _).continuousAt

lemma lead_cont (p : Site) (b : Box) : ContinuousAt p.lead b :=
  (coordinates (p.CA (plain b)) 2).continuousAt.comp (plain_cont b)

lemma decode_cont (p : Site) (b : Box) (h : p.lead b ≠ 0) :
    ContinuousAt p.decode b := by
  let f := plain_cont b
  refine f.fst.prodMk_nhds (f.snd.fst.prodMk_nhds ?_)
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (continuous_apply 7).continuousAt.div (p.lead_cont b) h
  · exact ((continuous_apply 6).continuousAt.div (p.lead_cont b) h).neg
  · exact continuousAt_const

variable {p : Site} {z : State} {s : ℝ}

theorem room (h : p.C z 2 ≠ 0) (d : z.2.2 2 = 0)
    {S : Set RealPhase.Snapshot}
    (c : ∀ᶠ u : State in 𝓝 z, p.Legal (s,u) ∧ p.hit (s,u) ∈ S) :
    Patch.room S (p.rows s) := by
  have q : p.lead (p.code z) ≠ 0 := by rw [p.lead_of]; exact h
  have t := p.decode_cont (p.code z) q
  have e : Tendsto p.decode (𝓝 (p.code z)) (𝓝 z) := by
    change Tendsto _ _ (𝓝 (p.decode (p.code z))) at t
    rw [p.left h d] at t
    exact t
  refine ⟨p.code z,?_⟩
  filter_upwards [e.eventually c,(p.lead_cont (p.code z)).eventually_ne q] with b a i
  exact ⟨_,a.2,(render a.1).trans (p.right b i)⟩

end
end Three.PoleChart.Site
