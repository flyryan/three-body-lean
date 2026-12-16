module

public import ThreeBody.SpaceRarityPriority

/-! # The first branch suffices for all curvatures through eleven -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Filter
open scoped Topology

def feasible (k r : ℝ) := ∃ t, Room k r t

lemma Strip.low_test (h : Strip k t) (hd : k*t≤1/4) (hr : 0<r) (hu : r≤1)
    (he : 0≤test k r t) : feasible k r := by
  obtain ⟨u,hu',hf⟩ := reach_test h hr he
  have h₁ := h.lower hu'.1 hu'.2
  obtain ⟨g,hg⟩ := h₁.evaluation hr hu hf
  have hp := h₁.low g ((mul_le_mul_of_nonneg_left hu'.2 (zero_lt_one.trans h.curve).le).trans hd)
  rw [hg] at hp
  exact ⟨u,hp⟩

lemma Strip.root_test (h : Strip k t) (g : Room k s t) : test k s t=0 := by
  rw [←scale_formula k s t h.determinant.ne',g.equation,zero_mul]

lemma low_reach (hk : 1<k) (hr : 0<r) (hs : r≤s) (h : Room k s t) (hd : k*t≤1/4) :
    feasible k r := by
  rcases hs.eq_or_lt with he|hl
  · exact ⟨t,he.symm ▸ h⟩
  have hu := pressure_bound (zero_lt_one.trans hk) h
  have z := strip_of_room hk (hr.trans hl) h
  exact z.low_test hd hr (by linarith only [hu,hl,h.time])
    ((z.root_test h).symm.le.trans (z.test_sub hr.le hl hu.le).le)

lemma modest_reach (hk : 1<k) (hu : k≤11) (hr : 0<r) (hs : r≤s) (h : Room k s t) :
    feasible k r := by
  rcases le_total (k*t) (1/4) with hl|hl
  · exact low_reach hk hr hs h hl
  have hm := hr.trans_le hs
  have z := strip_of_room hk hm h
  obtain ⟨h₁,h₂⟩ := z.secondary (point hk hm h) hl hu
  rw [press_eq hk h] at h₂
  obtain ⟨j,j₁,j₂⟩ := common_parameter h₁.le hu
  exact j.low_test j₁ hr (by linarith only [hs,h₂])
    (j₂.trans (j.test_sub hr.le (hs.trans_lt h₂) (by norm_num))).le

theorem positive_trial (hk : 1<k) : ∃ r, 0<r ∧ feasible k r := by
  obtain ⟨t,h,hd,ho⟩ := trial_positive hk
  have hc : ContinuousAt (fun r => test k r t) 0 := by
    unfold test Locator.det small large
    fun_prop
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<test k r t :=
    (continuousAt_const.eventually_lt hc ho).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,h₁,h₂⟩ := (he.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r ∧ r<1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨r,h₁,h.low_test hd.le h₁ h₂.le hr.le⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
