module

public import ThreeBody.SpaceRarityRates

/-! # The second derivative uses the same positive pivot -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Filter
open scoped Topology
variable {k t : ℝ} {x : Triple ℝ}

structure Changes (k t : ℝ) (x : Triple ℝ) : Prop where
  da : Dot (fun s => (velocity k s).u) x.u t
  dn : Dot (fun s => (velocity k s).v) x.v t
  dr : Dot (fun s => (velocity k s).w) x.w t

set_option maxHeartbeats 1000000 in
lemma Interior.changes (h : Interior k t) : ∃ x, Changes k t x := by
  have ha := h.first.da.diff
  have hn := h.first.dn.diff
  have hr := h.first.dr.diff
  have hd := h.denom.ne'
  have hp := h.pivotal.ne'
  have hd' : DifferentiableAt ℝ (fun s => den s (k*s)) t := h.den_dot.diff
  have hi : DifferentiableAt ℝ (fun s => skew s (k*s)) t := by
    unfold skew
    fun_prop (disch:=assumption)
  have hx : DifferentiableAt ℝ
      (fun s => pivot (axis k s) (mate k s) (location k s) s (k*s)) t := by
    unfold pivot lever c₀ c₁
    fun_prop
  have hu : DifferentiableAt ℝ (fun s => (velocity k s).u) t := by
    simp only [velocity,rate,solve,force,lever,c₁]
    fun_prop (disch:=assumption)
  have hv : DifferentiableAt ℝ (fun s => (velocity k s).v) t := by
    change DifferentiableAt ℝ (fun s => skew s (k*s)*(velocity k s).u +
      (force (axis k s) (mate k s) (location k s) s (k*s)).u/den s (k*s)) t
    simp only [force]
    fun_prop (disch:=assumption)
  have hw : DifferentiableAt ℝ (fun s => (velocity k s).w) t := by
    change DifferentiableAt ℝ (fun s => c₀ s*(velocity k s).u+c₁ s*(velocity k s).v +
      (force (axis k s) (mate k s) (location k s) s (k*s)).v) t
    simp only [force,c₀,c₁]
    fun_prop
  obtain ⟨u,ua⟩ := Dot.of_diff hu h.pos
  obtain ⟨v,vn⟩ := Dot.of_diff hv h.pos
  obtain ⟨w,wr⟩ := Dot.of_diff hw h.pos
  exact ⟨⟨u,v,w⟩,ua,vn,wr⟩

lemma Changes.system (j : Changes k t x) (h : Interior k t) :
    System (axis k t) (mate k t) (location k t) t (k*t) x
      (repeatForce (axis k t) (mate k t) (location k t) t (k*t) (velocity k t)) := by
  have ht := Dot.arg h.pos
  have hd := ht.scale k
  have ha := h.first.da
  have hn := h.first.dn
  have hr := h.first.dr
  constructor
  · have hdv := ((hd.scale 525).offset 125).times j.da
    have h₀ := ((ha.scale 525).offset 225).times hd
    have h₁ := (((Dot.const t 375).minus (hd.scale 1050)).times ht).times hn
    have he := (h.den_dot.times j.dn).same (hdv.plus (h₀.minus h₁))
      h.pos (h.stable.mono (fun _ hu => hu.velocity_system.second))
    simp only [repeatForce]
    linear_combination he
  · have h₀ := ((ht.scale 150).offset 36).times j.da
    have h₁ := (ht.times ((ht.scale 50).offset 36)).times j.dn
    have h₂ := ht.times (((Dot.const t (-30)).plus (ha.scale 150)).plus
      (((ht.scale 100).offset 36).times hn))
    have he := j.dr.same ((h₀.plus h₁).plus h₂)
      h.pos (h.stable.mono (fun _ hu => hu.velocity_system.third))
    simp only [repeatForce,c₀,c₁]
    linear_combination he
  have h₀ := (hn.times hr).times j.da
  have h₁ := (ha.scale 2).times ((hr.times j.dn).plus (hn.times j.dr))
  have h₂ := ((ha.scale (-4)).times hr).times hn
  have he := h₀.same (h₁.plus h₂) h.pos (h.stable.mono (fun _ hu => hu.velocity_system.first))
  simp only [repeatForce]
  linear_combination he

lemma Interior.second (h : Interior k t) : Changes k t (acceleration k t) := by
  obtain ⟨x,j⟩ := h.changes
  have he : x=acceleration k t :=
    (j.system h).answer h.toZone h.admissible.mean h.admissible.spread h.admissible.offset
  rw [←he]
  exact j

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
