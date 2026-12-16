module

public import ThreeBody.SpaceRarityLoss
public import ThreeBody.SpaceRaritySummit

/-! # The feasible offsets form one interval and contain the upper end -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

lemma Domain.positive_slack (h : Domain k t) (hd : k*t≤1/4) : 0<surplus k t := by
  obtain ⟨hp,hq⟩ := h.full.velocity_slack hd
  have h₁ := h.fit.mp ⟨hp.le,hq.le⟩
  apply h₁.lt_of_ne
  intro he
  have hu := h.cost_sq
  rw [surplus] at he
  rw [← sub_eq_zero.mp he.symm] at hu
  change (1+pressureAt k t/11)^2*(k*t-t)^2*track k t*t*gapRate k t < yieldRate k t^2 at hq
  linarith only [hu,hq]

lemma Strip.before (h : Strip k t) (hk : 11≤k) (h₀ : 0≤surplus k t)
    (ha : 0<a) (hu : a<t) : 0<surplus k a := by
  rcases le_total (k*a) (1/4) with hv|hv
  · exact ((h.lower ha hu.le).high_domain hk).positive_slack hv
  exact h₀.trans_lt (h.decreasing hk ha hv (left_mem_Icc.mpr hu.le)
    (right_mem_Icc.mpr hu.le) hu)

lemma room_price (hk : 1<k) (hr : 0<r) (g : Room k r t) :
    Domain k t ∧ pressureAt k t=r ∧ 0≤surplus k t := by
  obtain ⟨h,hp,hf⟩ := ((strip_of_room hk hr g).room_iff hr).mp g
  exact ⟨h,hp,h.fit.mp hf⟩

lemma Domain.room (h : Domain k t) (hv : 0≤surplus k t) : Room k (pressureAt k t) t :=
  h.toStrip.room h.admissible (h.fit.mpr hv)

lemma below_test (h : Strip k t) (hr : 0<r) (hu : r≤1) (he : 0<test k r t)
    (hp : k*t≤1/4 ∨ (11≤k ∧ 0≤surplus k t)) :
    ∃ u<t, Domain k u ∧ pressureAt k u=r ∧ 0<surplus k u := by
  obtain ⟨u,hu',hf⟩ := reach_test h hr he.le
  have hlt := hu'.2.lt_of_ne (fun h₁ => he.ne' (h₁ ▸ hf))
  have h₁ := h.lower hu'.1 hu'.2
  obtain ⟨g,hg⟩ := h₁.evaluation hr hu hf
  have j := h₁.domain g.root
  refine ⟨u,hlt,j,(j.pressure_eq g).trans hg,?_⟩
  rcases hp with hd|⟨hk,h₀⟩
  · exact j.positive_slack ((mul_le_mul_of_nonneg_left hu'.2 (zero_lt_one.trans h.curve).le).trans hd)
  exact h.before hk h₀ hu'.1 hlt

/-- Every strictly smaller positive offset is realized with positive
speed slack, even when the original offset had no slack. -/
lemma interior_witness (hk : 1<k) (hr : 0<r) (hs : r<s) (g : Room k s t) :
    ∃ u, Domain k u ∧ pressureAt k u=r ∧ 0<surplus k u := by
  have hm := hr.trans hs
  obtain ⟨h,_,hv⟩ := room_price hk hm g
  have hu := pressure_bound (zero_lt_one.trans hk) g
  have hb : r≤1 := by linarith only [hs,hu,g.time]
  by_cases hp : k*t≤1/4 ∨ (11≤k ∧ 0≤surplus k t)
  · have he := (h.root_test g).symm.trans_lt (h.test_sub hr.le hs hu.le)
    obtain ⟨u,_,ho⟩ := below_test h.toStrip hr hb he hp
    exact ⟨u,ho⟩
  have hl := lt_of_not_ge (fun h₁ => hp (Or.inr ⟨h₁,hv⟩))
  obtain ⟨h₁,h₂⟩ := h.secondary (point hk hm g)
    (le_of_not_ge (fun hd => hp (Or.inl hd))) hl.le
  rw [press_eq hk g] at h₂
  obtain ⟨j,j₁,j₂⟩ := common_parameter h₁.le hl.le
  have he := j₂.trans (j.test_sub hr.le (hs.trans h₂) (by norm_num))
  obtain ⟨u,_,ho⟩ := below_test j hr hb he (Or.inl j₁)
  exact ⟨u,ho⟩

lemma feasible.down (g : feasible k s) (hk : 1<k) (hr : 0<r) (hs : r≤s) : feasible k r := by
  rcases hs.eq_or_lt with h|h
  · exact h.symm ▸ g
  obtain ⟨_,ho⟩ := g
  obtain ⟨u,hu,he,hv⟩ := interior_witness hk hr h ho
  exact ⟨u,he ▸ hu.room hv.le⟩

theorem feasible_iff (hk : 1<k) (hr : 0<r) :
    feasible k r ↔ r≤summit k :=
  ⟨(peak hk).bound r,(peak hk).mem.down hk hr⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
