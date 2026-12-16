module

public import ThreeBody.SpatialTripleLimitCompare

/-! # Excluding the first contact with the error bound -/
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

variable {d : ℝ}

namespace Nearby
variable (h : Nearby G d Q V D f)
include h

lemma tighten (ht : t<date G) (hd : d≤(radius G t)^2/10) (hs : s≤t) :
    d≤(radius G s)^2/10 := by
  have he := h.toRange.anti (hs.trans_lt ht) ht hs
  exact hd.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (h.toRange.size_pos ht).le he 2) (by norm_num))

lemma tube (ht : t<date G) (hd : d≤(radius G t)^2/10) (hi : Icc 0 t ⊆ D) :
    Tube G d t D f := by
  let g (s : ℝ) := ‖f s-fall G s‖-d/radius G s
  have hc : ContinuousOn g (Icc 0 t) := by
    intro s hs
    have he := hs.2.trans_lt ht
    have hh := ((h.data.flight.laws s (hi hs)).cont.sub (h.toRange.physical he).1.cont).norm
    exact (hh.sub (continuousAt_const.div (h.toRange.falling he).continuousAt
      (h.toRange.size_pos he).ne')).continuousWithinAt
  have hz : g 0<0 := by
    dsimp [g]
    rw [h.data.position,h.toRange.start_point.1,h.toRange.start_radius,div_one]
    exact sub_neg.mpr (h.displacement.trans_lt (by linarith only [h.small]))
  refine ⟨ht,hd,hi,?_⟩
  intro x hx
  by_contra! hn
  have hv : 0≤g x := (sub_pos.mpr hn).le
  let A := {s : ℝ | s∈Icc 0 t ∧ g s=0}
  have he : A.Nonempty := by
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hx.1
      (hc.mono (Icc_subset_Icc_right hx.2)) (show (0:ℝ)∈Icc _ _ from ⟨hz.le,hv⟩)
    exact ⟨s,Icc_subset_Icc_right hx.2 hs,hs'⟩
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) (fun _ h => h.1)
  obtain ⟨u,⟨hu,hu'⟩,hmin⟩ := ha.exists_isLeast he
  have hb : Tube G d u D f := by
    refine ⟨hu.2.trans_lt ht,h.tighten ht hd hu.2,
      (Icc_subset_Icc_right hu.2).trans hi,?_⟩
    intro v hvt
    have hl := hvt.2.trans hu.2
    by_contra! hv
    have hv' : 0<g v := sub_pos.mpr hv
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hvt.1
      (hc.mono (Icc_subset_Icc_right hl)) (show (0:ℝ)∈Icc _ _ from ⟨hz.le,hv'.le⟩)
    have hm := hmin (show s∈A from ⟨Icc_subset_Icc_right hl hs,hs'⟩)
    exact hv'.ne' ((congrArg g (le_antisymm (hvt.2.trans hm) hs.2)).trans hs')
  have hp := h.improve hb u (right_mem_Icc.mpr hu.1)
  exact (hp.trans_lt (h.toRange.smaller hb.valid hu.1 h.small)).ne (sub_eq_zero.mp hu')

end Nearby

end TripleLimit
end ThreeBody.Space
