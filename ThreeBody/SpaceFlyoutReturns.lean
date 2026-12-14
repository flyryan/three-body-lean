module

public import ThreeBody.SpaceFlyoutVirial

/-! # Binding energy and nontrivial angular momentum recur at arbitrarily late times -/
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

lemma effect_bound {k : Bounds M} (h : k.Zone (f t)) :
    |effect M f t| ≤ 2*(M.G*M.m₁)*k.L^2/k.gap (f t)^3 := by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left h.tide (norm_nonneg _)).trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg h.outer.le 3)
  have hm := mul_pos M.grav M.h₁
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.small 2) hm.le]

lemma Annulus.calm (h : Annulus f D T a B) (o : Outgoing M f B U v) :
    ∀ᶠ t in atTop, |effect M f t| ≤ gm M/B/4 := by
  have hp : 0 < gm M/B/4 := div_pos (div_pos (gm_pos M) h.upper) (by norm_num)
  have hx : Tendsto (fun t => 2*(M.G*M.m₁)*B^2/gap M f B t^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp o.leaves)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,
    hx.eventually (gt_mem_nhds hp)] with t ht hu hm
  have he := effect_bound (h.zone o.pace ht (o.far t hu))
  rw [h.distance] at he
  exact he.trans (le_of_lt hm)

lemma Annulus.binding (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (o : Outgoing M f B U v) :
    ∃ᶠ t in atTop, specific M (f t) (deriv f t) < -(gm M/B/4) := by
  by_contra hy
  have hc : 0 < gm M/B/4 := div_pos (div_pos (gm_pos M) h.upper) (by norm_num)
  refine bounded (p:=fun t => ‖pair (f t)‖^2/2) (q:=dilation f) (B:=B^2/2) hc ?_
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,h.calm o,
    not_frequently.mp hy] with t ht hu he hn
  obtain ⟨ha,hr⟩ := h.pairBounds t ht
  have hp := h.lower.trans_le ha
  obtain ⟨hf,hd⟩ := h.motion H ht (o.far t hu)
  refine ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by norm_num),
    squared_rate hf,_,virial hf hd hp,?_⟩
  linarith only [(abs_le.mp he).1,le_of_not_gt hn,
    div_le_div_of_nonneg_left (gm_pos M).le hp hr]

lemma bend_bound (ha : 0 < a) (hl : a ≤ ‖pair (f t)‖) (hr : ‖pair (f t)‖ ≤ B)
    (he : |effect M f t| ≤ gm M/B/4)
    (hs : ‖spin (f t) (deriv f t)‖^2 ≤ gm M*a/2) :
    gm M/B/4/B ≤ -bend M f t := by
  have hp := ha.trans_le hl
  have hk := gm_pos M
  have hv : ‖spin (f t) (deriv f t)‖^2 / ‖pair (f t)‖^2 ≤ gm M/‖pair (f t)‖/2 := by
    apply le_trans (div_le_div_of_nonneg_right
      (hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hk.le)
        (by norm_num))) (pow_nonneg hp.le 2))
    apply le_of_eq
    field_simp
  rw [bend,← neg_div]
  apply le_trans (div_le_div_of_nonneg_left (by have := hp.trans_le hr; positivity) hp hr)
  apply div_le_div_of_nonneg_right _ hp.le
  linarith only [hv,(abs_le.mp he).2,div_le_div_of_nonneg_left hk.le hp hr]

lemma Annulus.rotates (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (o : Outgoing M f B U v) :
    ∃ᶠ t in atTop, √(gm M*a/2) < ‖spin (f t) (deriv f t)‖ := by
  by_contra hy
  have hc : 0 < gm M/B/4/B :=
    div_pos (div_pos (div_pos (gm_pos M) h.upper) (by norm_num)) h.upper
  refine bounded (p:=fun t => -‖pair (f t)‖) (q:=fun t => -radial f t) (B:=0) hc ?_
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,h.calm o,
    not_frequently.mp hy] with t ht hu he hn
  obtain ⟨ha,hr⟩ := h.pairBounds t ht
  have hp := h.lower.trans_le ha
  obtain ⟨hf,hd⟩ := h.motion H ht (o.far t hu)
  refine ⟨neg_nonpos.mpr hp.le,(separation_rate hf hp).neg,_,
    (bend_rate hf hd hp).neg,bend_bound h.lower ha hr he ?_⟩
  have hx := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hn) 2
  rwa [Real.sq_sqrt (div_pos (mul_pos (gm_pos M) h.lower) (by norm_num)).le] at hx

end Detection

end Tidal

end ThreeBody.Space
