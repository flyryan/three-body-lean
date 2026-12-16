module

public import ThreeBody.SpaceRarityLow

/-! # Monotonicity on the compact rectangle -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology

/-- The remaining variation takes place in a single compact rectangle. -/
abbrev window := Icc (19/2:ℝ) (21/2)
abbrev core := Icc (7/1024:ℝ) (21/2048)
abbrev localBand := Icc (15/2048:ℝ) (33/4096)

variable {k t : ℝ}

lemma band_mem (h : t∈localBand) : t∈core :=
  ⟨by linarith only [h.1],by linarith only [h.2]⟩

lemma in_core (hk : k∈window) (ht : t∈core) : Interior k t := by
  have h : 1<k := by linarith only [hk.1]
  have h₀ : Zone k (1/256) := ⟨h,le_rfl,by norm_num,by linarith only [hk.2]⟩
  have h₁ : Zone k (1/96) := ⟨h,by norm_num,by norm_num,by linarith only [hk.2]⟩
  exact h₀.inside h₁ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

lemma across_core (hk : k∈window) (ht : t∈core) : Lateral k t := by
  have h := (in_core hk ht).toZone
  have hl : k*t<7/64 := by
    have hp := mul_le_mul_of_nonneg_left ht.2 (zero_lt_one.trans h.curve).le
    linarith only [hp,hk.2]
  refine ⟨h,?_⟩
  have he : ContinuousAt (fun j => j*t) k := by fun_prop
  filter_upwards [lt_mem_nhds h.curve,he.eventually (gt_mem_nhds hl)] with j hj he
  exact ⟨hj,h.lower,h.upper,le_of_lt he⟩

lemma increasing_U (ht : t∈core) : StrictMonoOn (fun k => U k t) window := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact moving_on rock continuousOn_id continuousOn_const
      (fun _ hk => (in_core hk ht).toZone)
  intro k hk
  have h := across_core (interior_subset hk) ht
  change 0<deriv (fun j => (moving j t rock).val) k
  rw [(h.calculate rock).ordinary.deriv]
  exact div_pos (h.lifted (interior_subset hk) ht) h.pos_k

lemma decreasing_V (ht : t∈localBand) : StrictAntiOn (fun k => V k t) window := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact moving_on slide continuousOn_id continuousOn_const
      (fun _ hk => (in_core hk (band_mem ht)).toZone)
  intro k hk
  have h := across_core (interior_subset hk) (band_mem ht)
  change deriv (fun j => (moving j t slide).val) k<0
  rw [(h.calculate slide).ordinary.deriv]
  exact div_neg_of_neg_of_pos (h.falling (interior_subset hk) ht).1 h.pos_k

lemma descending_U (hk : k∈window) : StrictAntiOn (U k) localBand := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact moving_on rock continuousOn_const continuousOn_id
      (fun _ ht => (in_core hk (band_mem ht)).toZone)
  intro t ht
  have h := in_core hk (band_mem (interior_subset ht))
  change deriv (fun j => (moving k j rock).val) t<0
  rw [(h.calculation rock).1.ordinary.deriv]
  exact div_neg_of_neg_of_pos (h.falling hk (interior_subset ht)).2 h.pos

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
