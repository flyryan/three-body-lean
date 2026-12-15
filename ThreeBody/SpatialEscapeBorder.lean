module

public import ThreeBody.SpatialEscapeStrict

/-! # Non-strict energy and speed tests force strict escape -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


/-- Both energy inequalities can be weak. The proposed pair length
must still strictly exceed its current length. -/
structure Border (M : Masses) (e L : ℝ) (f : ℝ → Triple3) (T : ℝ) : Prop where
  inside : innerRadius (f T) < L
  outside : heavy M*L < rho M f T
  out : 0 < radialSpeed M f T
  fast : 0 ≤ score M L f T
  binding : e + pairProduct M/L ≤ outerMass M * score M L f T / 2

lemma Certificate.border (h : Certificate M e L f T) : Border M e L f T :=
  ⟨Test.inside h,Test.outside h,Test.out h,(Test.fast h).le,(Test.binding h).le⟩

namespace Border
variable (i : Border M e L f T)
include i

lemma band : Band M L (f T) := ⟨i.inside.le,i.outside⟩

lemma restart (H : Flight M e D f) (ht : T ∈ D) :
    ∀ᶠ s in 𝓝[>] T, s ∈ D ∧ Certificate M e L f s ∧ score M L f T < score M L f s := by
  have hi : ContinuousAt (fun s => innerRadius (f s)) T :=
    pair_cont.norm.continuousAt.comp (H.laws _ ht).cont
  have hr := (i.band.distance_rate (H.laws _ ht)).continuousAt
  have hv := (i.band.speed_rate H ht).continuousAt
  filter_upwards [(eventually_mem_set.mpr (H.isOpen.mem_nhds ht)).filter_mono nhdsWithin_le_nhds,
    (hi.eventually (gt_mem_nhds i.inside)).filter_mono nhdsWithin_le_nhds,
    (hr.eventually (lt_mem_nhds i.outside)).filter_mono nhdsWithin_le_nhds,
    (hv.eventually (lt_mem_nhds i.out)).filter_mono nhdsWithin_le_nhds,
    score_rises H ht i.inside i.outside i.out] with s hd hb hn hu hs
  exact ⟨hd,⟨hb,hn,hu,i.fast.trans_lt hs,i.binding.trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs (outer_pos M)) two_pos)⟩,hs⟩

lemma later (H : Journey M e D f) (ht : T ∈ D) (h : T < t) :
    t ∈ D ∧ innerRadius (f t) < L ∧ rho M f T < rho M f t ∧
    0 < radialSpeed M f t ∧ score M L f T < score M L f t := by
  have hd := i.band.distance_rate (H.laws _ ht)
  have hg := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE T)).eventually (lt_mem_nhds i.out)
  obtain ⟨s,⟨hs,hs'⟩,ha,hm,hc,hk⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h)).and
    (hg.and (i.restart H.toFlight ht))).exists
  rw [slope_def_field] at ha
  have hh := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs)).mp ha)
  obtain ⟨v,hv,hf⟩ := hc.exit H hm
  exact ⟨hf.full hs'.le,hf.pair _ hs'.le,hh.trans_le ((le_add_of_nonneg_right
    (mul_nonneg hf.speed.le (sub_nonneg.mpr hs'.le))).trans (hf.away _ hs'.le)),
    hf.speed.trans (hf.pace _ hs'.le),hk.trans_le (hv ▸ hf.bounds _ hs'.le)⟩

theorem outcome (H : Journey M e D f) (ht : T ∈ D) : BoundedPair.Outcome D f := by
  obtain ⟨_,hs,hc,_⟩ := (i.restart H.toFlight ht).exists
  exact hc.outcome H hs

end Border

end Tidal.Endpoint

end ThreeBody.Space
