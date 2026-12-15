module

public import ThreeBody.SpatialTubeBands

/-! # The exact leading coefficient for the total length -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable {H : Curve φ}

/-- Measure of the approximating union with two independent cutoffs. -/
def estimate (H : Curve φ) (c a b h : ℝ) :=
  (2*(c*h^3)*((cut a h:ℝ)+1)+(H.contact (cut b h)-H.tuned))/h^2

lemma estimate_limit (g : Laws H c) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (estimate H c a b) (𝓝[>] 0) (𝓝 (2*c*a+c/b^2)) := by
  have h₁ := (cut_limit ha).const_mul (2*c)
  have h₂ := (g.offset.comp (cut_top hb)).div ((cut_limit hb).pow 2) (by positivity)
  refine (h₁.add h₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h ht
  have hh : 0 < h := ht
  have hn : 0 < ((cut b h:ℝ)+1) := by positivity
  simp only [Pi.div_apply,Function.comp_apply,estimate]
  field_simp

lemma parameter (c : ℝ) {l : ℝ} (hl : l < 3*c) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ l < 2*c*a+c/b^2 := by
  have ht : Tendsto (fun d : ℝ => 2*c*(1-d)+c/(1+d)^2) (𝓝[>] 0) (𝓝 (3*c)) := by
    have he : 3*c = 2*c*(1-0)+c/(1+0)^2 := by ring
    rw [he]
    exact ((hsmall.const_sub 1).const_mul (2*c)).add
      (tendsto_const_nhds.div ((hsmall.const_add 1).pow 2) (by norm_num))
  obtain ⟨d,hd,ha,hb⟩ := ((ht.eventually (lt_mem_nhds hl)).and
    ((hsmall.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)).exists
  change 0 < d at hb
  exact ⟨1-d,1+d,by linarith,by linarith,by linarith,hd⟩

/-- Length at velocity tolerance c h³, as h decreases to zero. -/
theorem scaled (g : Laws H c) :
    Tendsto (fun h : ℝ => volume.real (tube H (c*h^3))/h^2) (𝓝[>] 0) (𝓝 (3*c)) := by
  have hc := g.positive
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨a,b,ha,ha',hb,hm⟩ := parameter c hl
    have he := estimate_limit g ha (zero_lt_one.trans hb)
    filter_upwards [he.eventually (lt_mem_nhds hm),eventual_left g ha ha',
      eventual_right g hb,self_mem_nhdsWithin] with h hh hN hK hp
    have ht : 0 < h := hp
    exact hh.trans_le (div_le_div_of_nonneg_right (lower H (by positivity)
      (order_cut (ha'.trans hb).le ht) hN hK) (sq_nonneg _))
  intro l hl
  have he := estimate_limit g zero_lt_one zero_lt_one
  rw [show 2*c*1+c/1^2 = 3*c by ring] at he
  filter_upwards [he.eventually (gt_mem_nhds hl),self_mem_nhdsWithin] with h hh hp
  have ht : 0 < h := hp
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (upper H (cut 1 h) (show 0 ≤ c*h^3 by positivity)) (sq_nonneg _)) hh

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
