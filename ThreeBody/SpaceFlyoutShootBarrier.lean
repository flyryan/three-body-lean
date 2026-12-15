module

public import ThreeBody.SpaceFlyoutShootGeometry

/-! # A one sided torque estimate with zero final value -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

lemma rises {P : ℝ → ℝ} (h : HasDerivAt P a t) (ha : 0 < a) (hs : t < s) :
    ∃ u ∈ Ioo t s, P t < P u := by
  have hl := h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have he₀ : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,he,hi⟩ := ((hl.eventually (lt_mem_nhds ha)).and
    (he₀.and (eventually_mem_set.mpr (gt_mem_nhds (sub_pos.mpr hs)) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))))).exists
  change d < s-t at hi
  have hp : 0 < d := he
  change 0 < d⁻¹ • (P (t+d) - P t) at hd
  rw [smul_eq_mul,inv_mul_eq_div,lt_div_iff₀ hp,zero_mul] at hd
  exact ⟨t+d,⟨by linarith,by linarith⟩,sub_pos.mp hd⟩

lemma from_above {P : ℝ → ℝ} (hc : ContinuousOn P (Ici 0))
    (hi : Tendsto P atTop (𝓝 0))
    (hd : ∀ u ≥ 0, 0 < P u → ∃ a, HasDerivAt P a u ∧ 0 < a)
    (ht : 0 ≤ t) : P t ≤ 0 := by
  by_contra! hp
  obtain ⟨s,hs,he⟩ := ((eventually_gt_atTop t).and (hi.eventually (gt_mem_nhds hp))).exists
  obtain ⟨u,hu,hg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.le)
    (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)))
  have htu : P t ≤ P u := hg (left_mem_Icc.mpr hs.le)
  have hus : u < s := hu.2.lt_of_ne (fun h => (not_lt_of_ge htu) (h.symm ▸ he))
  obtain ⟨v,hv,hpos⟩ := hd u (ht.trans hu.1) (hp.trans_le htu)
  obtain ⟨w,hw,hw'⟩ := rises hv hpos hus
  exact hw'.not_ge (hg (show w ∈ Icc t s from ⟨hu.1.trans hw.1.le,hw.2.le⟩))

def factor (u : ℝ) := 1 - 1/(100+u)

lemma factor_rate (ht : 0 ≤ t) : HasDerivAt factor (1/(100+t)^2) t := by
  have hx : 100+t ≠ 0 := by positivity
  convert! ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).const_add 100) hx).const_sub 1 using 1
  ring

lemma factor_pos (ht : 0 ≤ t) : 0 < factor t ∧ factor t < 1 := by
  have hp : 0 < 100+t := by positivity
  unfold factor
  exact ⟨sub_pos.mpr (by rw [div_lt_iff₀ hp]; linarith),sub_lt_self _ (by positivity)⟩

/-- Absolute derivative smallness would be too much to ask. It suffices
to rule out a large adverse torque on either side of zero. -/
lemma side {J B : ℝ → ℝ} (hd : ∀ u ≥ 0, HasDerivAt J (B u) u)
    (hi : Tendsto J atTop (𝓝 0))
    (hb : ∀ u ≥ 0, -(1/(100+u)^2)*|J u| ≤ B u) (ht : 0 ≤ t) : J t ≤ 0 := by
  let P := fun u => factor u * J u
  have hp (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt P (1/(100+u)^2 * J u + factor u * B u) u :=
    (factor_rate hu).mul (hd u hu)
  have hf : Tendsto factor atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℝ => 100+u) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    change Tendsto (fun u => 1-1/(100+u)) atTop (𝓝 (1:ℝ))
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_div_atTop 1)
  have hl : Tendsto P atTop (𝓝 0) := by simpa [P] using hf.mul hi
  have hu : P t ≤ 0 := by
    apply from_above (fun u h => (hp u h).continuousAt.continuousWithinAt) hl _ ht
    intro u h hh
    have hx := factor_pos h
    have hj : 0 < J u := pos_of_mul_pos_right hh hx.1.le
    have he := hb u h
    rw [abs_of_pos hj] at he
    refine ⟨_,hp u h,?_⟩
    have hq := mul_le_mul_of_nonneg_left he hx.1.le
    have hy : 0 < 1/(100+u)^2*J u := by positivity
    linarith only [hq,mul_lt_mul_of_pos_right hx.2 hy]
  exact nonpos_of_mul_nonpos_right hu (factor_pos ht).1

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
