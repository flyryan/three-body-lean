module

public import ThreeBody.SpaceFlyoutReturns

/-! # Integrable torque gives a uniform positive angular-momentum reserve -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

lemma Outgoing.cool (o : Outgoing M f B U v) (k : Bounds M) (c : ℝ) :
    Tendsto (fun t => k.tail c (f t)) atTop (𝓝 0) := by
  have hg : Tendsto (fun t => k.gap (f t)) atTop atTop := by
    simpa only [Bounds.gap,rho,sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(k.w*k.L)) o.unbounded
  exact tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hg).const_mul_atTop
      (mul_pos (by norm_num) k.pace))

lemma Annulus.change (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (o : Outgoing M f B U v) (hT : T ≤ s) (hU : U ≤ s) (ht : s ≤ t) :
    let k := h.scale M o.pace
    ‖spin (f t) (deriv f t)-spin (f s) (deriv f s)‖ ≤ k.tail k.torque (f s) := by
  intro k
  have hm (u : ℝ) (hu : s ≤ u) := h.motion H (hT.trans hu) (o.far u (hU.trans hu))
  have hz (u : ℝ) (hu : s ≤ u) : k.Zone (f u) :=
    h.zone o.pace (hT.trans hu) (o.far u (hU.trans hu))
  apply le_trans _ (sub_le_self _ (k.cost_nonneg k.torque_pos.le (f t)))
  refine displacement (m:=fun w => spin (f w) (deriv f w))
    (g₀:=fun w => k.tail k.torque (f w)) ht ?_
  intro u hu
  obtain ⟨hx,hy⟩ := hm u hu.1
  obtain ⟨w,hw,he⟩ := Bounds.tail_rate (hz u hu.1) hx
    (o.rapid u (hU.trans hu.1)).le k.torque_pos.le
  exact ⟨_,_,Bounds.spin_rate hx hy,hw,(hz u hu.1).torque_le.trans he⟩

/-- If the angular momentum could become arbitrarily small, its total
remaining variation would prevent the recurrent lower bound. -/
theorem Annulus.spin_floor (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (o : Outgoing M f B U v) :
    ∀ᶠ t in atTop, √(gm M*a/2)/2 < ‖spin (f t) (deriv f t)‖ := by
  let k := h.scale M o.pace
  have hδ : 0 < √(gm M*a/2)/2 :=
    div_pos (Real.sqrt_pos.mpr (div_pos (mul_pos (gm_pos M) h.lower) (by norm_num))) (by norm_num)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,
    (o.cool k k.torque).eventually (gt_mem_nhds hδ)] with s hs hu hc
  obtain ⟨t,ht,hs'⟩ := frequently_atTop.mp (h.rotates H o) s
  have hm : ‖spin (f t) (deriv f t)-spin (f s) (deriv f s)‖ < √(gm M*a/2)/2 :=
    lt_of_le_of_lt (h.change H o hs hu ht) hc
  linarith only [hs',hm,norm_sub_norm_le (spin (f t) (deriv f t)) (spin (f s) (deriv f s))]

end Detection

end Tidal

end ThreeBody.Space
