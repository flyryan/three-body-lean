module

public import ThreeBody.SpatialTripleLimitFirst

/-! # A close approach certified from launch data alone -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {d p : ℝ}

namespace Nearby
variable (h : Nearby G d Q V D f)
include h

lemma covers (ht : t<date G) (hd : d≤(radius G t)^2/10) : Icc 0 t ⊆ D := by
  have H := h.data
  have hm := H.flight.origin
  by_contra hn
  have hb : ∀ s∈D,s≤t := fun s hs => le_of_not_gt fun he =>
    hn ((Icc_subset_Icc_right he.le).trans (H.flight.interval.Icc_subset hm hs))
  have ha : BddAbove D := ⟨t,hb⟩
  have he : sSup D ≤ t := csSup_le ⟨0,hm⟩ hb
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.flight.isOpen.mem_nhds hm) |>.filter_mono
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists
  have hh : 0<sSup D := lt_of_lt_of_le h₁ (le_csSup ha h₂)
  have hz : Tendsto (fun u => ‖(f u).2.1-(f u).1‖) (𝓝[<] (sSup D)) (𝓝 0) := by
    have hf := H.ends.1 ha
    have hc : Continuous (fun q : Triple3 => ‖q.2.1-q.1‖) := by fun_prop
    simpa only [Function.comp_def,diag,sub_self,norm_zero] using (hc.tendsto _).comp hf
  have hh' : 0<4*radius G t := mul_pos (by norm_num) (h.toRange.size_pos ht)
  obtain ⟨s,hs,hx⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hh)).and
    (hz.eventually (gt_mem_nhds hh'))).exists
  obtain ⟨v,hv,hsv⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨0,hm⟩) hs.2
  have hl := hs.2.le.trans he
  have hw := h.tube (hl.trans_lt ht) (h.tighten ht hd hl)
    ((Icc_subset_Icc_right hsv.le).trans (H.flight.interval.Icc_subset hm hv))
  have hr := (h.edges_safe hw (right_mem_Icc.mpr hs.1.le)).1.1
  exact hx.not_ge ((mul_le_mul_of_nonneg_left (h.toRange.anti (hl.trans_lt ht) ht hl)
    (by norm_num : (0:ℝ)≤4)).trans hr)

theorem estimates (ht : t<date G) (hd : d≤(radius G t)^2/10) :
    Icc 0 t ⊆ D ∧ ∀ u∈Icc 0 t,
      ‖f u-fall G u‖≤xLimit G d u ∧ ‖deriv f u-deriv (fall G) u‖≤vLimit G d u ∧
        Edges (f u) (radius G u) ∧ Sundman.ordinary (f u) := by
  have k := h.tube ht hd (h.covers ht hd)
  refine ⟨k.interval,fun u hu => ?_⟩
  have he := h.edges_safe k hu
  exact ⟨h.improve k u hu,h.speed_control k u hu,he,
    he.ordinary (h.toRange.size_pos (hu.2.trans_lt ht))⟩

theorem approach (hp : 0<p) (hl : p<1) (hd : d≤p^2/10) :
    ∃ t∈Ioo 0 (date G), radius G t=p ∧ Icc 0 t ⊆ D ∧
      (∀ u∈Icc 0 t, Sundman.ordinary (f u)) ∧ Edges (f t) p := by
  obtain ⟨t,ht,hp⟩ := h.toRange.reach hp hl
  obtain ⟨hi,hj⟩ := h.estimates ht.2 (by rw [hp];exact hd)
  refine ⟨t,ht,hp,hi,fun u hu => (hj u hu).2.2.2,?_⟩
  rw [←hp]
  exact (hj t (right_mem_Icc.mpr ht.1.le)).2.2.1

end Nearby

end TripleLimit
end ThreeBody.Space
