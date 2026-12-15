module

public import ThreeBody.SpaceFlyoutCoulombInfinite

/-! # Comparison of rates against an increasing unbounded variable -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

variable {p q z : ℝ → ℝ}

lemma quotient_grows (hq : Tendsto q atTop atTop)
    (hd : ∀ᶠ t in atTop, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt q v t ∧
      HasDerivAt p (z t*v) t) (hz : Tendsto z atTop (𝓝 a)) (hb : b < a) :
    ∀ᶠ t in atTop, b < p t/q t := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hd.and (hz.eventually (lt_mem_nhds hc')))
  filter_upwards [eventually_ge_atTop s,hq.eventually (eventually_gt_atTop (0:ℝ)),
    hq.eventually (eventually_gt_atTop ((c*q s-p s)/(c-b)))] with t ht hp hu
  have hf : p s - c*q s ≤ p t - c*q t := by
    apply increase (p₀:=fun u => p u - c*q u) ht
    intro u hh
    obtain ⟨⟨v,hv,h₁,h₂⟩,h₃⟩ := hs u hh.1
    exact ⟨_,h₂.sub (h₁.const_mul c),sub_nonneg.mpr (mul_le_mul_of_nonneg_right h₃.le hv)⟩
  rw [lt_div_iff₀ hp]
  linarith only [hf,(div_lt_iff₀ (sub_pos.mpr hc)).mp hu]

lemma quotient (hq : Tendsto q atTop atTop)
    (hd : ∀ᶠ t in atTop, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt q v t ∧
      HasDerivAt p (z t*v) t) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun t => p t/q t) atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨fun _ hb => quotient_grows hq hd hz hb,?_⟩
  intro b hb
  have he : ∀ᶠ t in atTop, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt q v t ∧
      HasDerivAt (fun s => -p s) (-z t*v) t := by
    filter_upwards [hd] with t ht
    obtain ⟨v,hv,h₁,h₂⟩ := ht
    exact ⟨v,hv,h₁,by rw [neg_mul]; exact h₂.neg⟩
  filter_upwards [quotient_grows hq he hz.neg (neg_lt_neg hb)] with t ht
  rwa [neg_div,neg_lt_neg_iff] at ht

lemma ratio (hd : ∀ᶠ t in atTop, HasDerivAt p (z t) t) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun t => p t/t) atTop (𝓝 a) := by
  apply quotient (q:=fun t => t) tendsto_id _ hz
  filter_upwards [hd] with t ht
  exact ⟨1,one_pos.le,hasDerivAt_id' t,by rwa [mul_one]⟩

lemma outward (hh : 0 ≤ j.limit) :
    ∀ᶠ t in atTop, 0 < pairing f t ∧ 0 < lengthAt f t ∧
      HasDerivAt (lengthAt f) (pairing f t/lengthAt f t) t ∧
      HasDerivAt (pairing f) (residual M e f t + gm M / lengthAt f t) t := by
  obtain ⟨v,hv,h⟩ := j.expansion hh
  filter_upwards [j.late,h] with t ht hp
  have hr := separated (hv.trans_le hp)
  refine ⟨hv.trans_le hp,hr,Detection.separation_rate
    ((j.law ht).regular (j.ordinary ht hr)).2.1.hasDerivAt hr,?_⟩
  rw [residual,add_right_comm]
  exact j.virial ht hr

end Channel

end Tidal.LongRange

end ThreeBody.Space
