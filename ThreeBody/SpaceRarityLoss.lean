module

public import ThreeBody.SpaceRarityOuter1

/-! # Strict decrease of available speed on the remaining interval -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Filter Set Rarity.Hull
open scoped Topology
variable {k t u : ℝ}

lemma Domain.strict_loss (h : Domain k t) (hk : 11≤k) (ht : 1/4≤k*t) :
    differenceRate k t<0 := by
  obtain ⟨_,_,_,hc,hf⟩ := h.full.screen cert_descending (by
    intro T D hu hv
    have h₁ := (quarter hv).not_below (by linarith only [ht])
    have h₂ := (edge hv).not_above (by linarith only [h.tilt])
    have h₃ := (eleven hu hv).not_below
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hk h.pos.le))
    simp only [farEdge,h₁,h₂,h₃,Bool.false_or])
  exact hc.descends h hf

set_option maxHeartbeats 650000 in
lemma surplus_on {X : Type} [TopologicalSpace X] {s : Set X} {k t : X → ℝ}
    (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Domain (k i) (t i)) :
    ContinuousOn (fun i => surplus (k i) (t i)) s := by
  have ha := track_on hk ht hz
  have hn := gapRate_on hk ht hz
  have hr := pressure_on hk ht hz
  have he : ∀ i∈s, 4*k i-3≠0 :=
    fun i hi => ne_of_gt (by linarith only [(hz i hi).curve])
  have hu : ∀ i∈s, spanAt (k i) (t i)≠0 := fun i hi => (hz i hi).span_pos.ne'
  unfold spanAt at hu
  unfold surplus speedCost fractionAt radical spanAt yieldRate Narrow.P3
  fun_prop (disch:=assumption)

lemma Strip.domain_on (h : Strip k t) (hk : 11≤k) (hu : 0<u) :
    ∀ s∈Icc u t, Domain k s := fun _ hs =>
  (h.lower (hu.trans_le hs.1) hs.2).high_domain hk

theorem Strip.decreasing (h : Strip k t) (hk : 11≤k) (hu : 0<u) (hl : 1/4≤k*u) :
    StrictAntiOn (surplus k) (Icc u t) := by
  have hc : ContinuousOn (surplus k) (Icc u t) :=
    surplus_on (k:=fun _ => k) (t:=id) continuousOn_const continuousOn_id (h.domain_on hk hu)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  rw [interior_Icc]
  intro s hs
  have hh : Local k s :=
    ⟨h.domain_on hk hu _ (Ioo_subset_Icc_self hs),
      (show ∀ᶠ z in 𝓝 s, z∈Icc u t from Icc_mem_nhds hs.1 hs.2).mono (h.domain_on hk hu)⟩
  have hl₁ := hl.trans (mul_le_mul_of_nonneg_left hs.1.le (zero_lt_one.trans h.curve).le)
  rw [hh.surplus_dot.ordinary.deriv]
  exact div_neg_of_neg_of_pos (hh.strict_loss hk hl₁) hh.pos

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
