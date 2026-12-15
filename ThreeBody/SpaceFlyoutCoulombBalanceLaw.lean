module

public import ThreeBody.SpaceFlyoutCoulombMonotone

/-! # The expansion measure must reach a positive level -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Forward
variable (j : Forward M e D f)

include j

lemma forced_growth (hs : 0 ≤ s) (hd : 0 < dilationAt M f s)
    (ha : 0 < a)
    (h : ∀ t ≥ s, Sundman.ordinary (f t) →
      a ≤ potential M f t-score M e f t) :
    Tendsto (score M e f) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp j.unbounded
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop s,(hl.const_mul_atTop ha).eventually
    (eventually_ge_atTop (b - (score M e f s-a*log (radiusAt M f s))))] with t ht he
  have hc : score M e f s - a*log (radiusAt M f s) ≤
      score M e f t - a*log (radiusAt M f t) := by
    apply j.compare (p:=fun u => score M e f u-a*log (radiusAt M f u)) hs ht
    · intro u hu
      exact (j.score_cont (hs.trans hu.1)).sub
        ((j.log_rate (hs.trans hu.1)).continuousAt.const_mul a)
    intro u hu ho
    have hp := hs.trans hu.1.le
    refine ⟨_,?_,(j.score_rate hp ho).sub ((j.log_rate hp).const_mul a)⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (h u hu.1.le ho)
      (j.pace_pos hp (hd.trans_le (j.momentum hs hu.1.le))).le)
  simp only [Function.comp_apply] at he
  linarith only [hc,he]

lemma floor : ∀ᶠ t in atTop, kappa M ≤ score M e f t := by
  obtain ⟨s,hs,hd⟩ := j.expands
  by_cases ht : ∃ t ≥ s, kappa M ≤ score M e f t
  · obtain ⟨t,ht,hk⟩ := ht
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hk.trans (j.increasing (hs.trans ht) (hd.trans_le (j.momentum hs ht)) hu)
  push Not at ht
  have hi := j.forced_growth hs hd (kappa_pos M) (by
    intro t ht' ho
    unfold potential
    linarith only [slope M ho,ht t ht'])
  exact hi.eventually (eventually_ge_atTop _)

lemma unlimited (hh : ¬∃ K : ℝ, ∀ᶠ t in atTop, score M e f t ≤ K) :
    Tendsto (score M e f) atTop atTop := by
  obtain ⟨s,hs,hd⟩ := j.expands
  apply tendsto_atTop.2
  intro b
  have hc : ∃ᶠ t in atTop, b < score M e f t :=
    (not_eventually.mp (show ¬∀ᶠ t in atTop, score M e f t ≤ b from fun h => hh ⟨b,h⟩)).mono
      fun _ h => lt_of_not_ge h
  obtain ⟨t,hb,ht⟩ := (hc.and_eventually (eventually_ge_atTop s)).exists
  filter_upwards [eventually_ge_atTop t] with u hu
  exact hb.le.trans (j.increasing (hs.trans ht) (hd.trans_le (j.momentum hs ht)) hu)

lemma ordinary_often (hb : ¬Tendsto (score M e f) atTop atTop) (ha : 0 < a) :
    ∃ᶠ t in atTop, Sundman.ordinary (f t) ∧
      potential M f t-score M e f t < a := by
  by_contra hn
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (((eventually_ge_atTop (0:ℝ)).and j.expanding).and (not_frequently.mp hn))
  obtain ⟨hx,hp⟩ := (hs s le_rfl).1
  exact hb (j.forced_growth hx hp ha fun _ ht ho =>
    le_of_not_gt fun h => (hs _ ht).2 ⟨ho,h⟩)

end Forward

end Tidal.LongRange

end ThreeBody.Space
