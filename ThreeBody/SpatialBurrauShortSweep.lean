module

public import ThreeBody.SpatialBurrauReading

/-! # A two-unit return bound in physical time for every horizontal bearing -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

open Anomaly

lemma Stretch.tide_ceiling (h : Stretch f T t) :
    ‖tide (f t)‖ ≤ 1/1800 := by
  have hl := sub_nonneg.mpr h.time
  have hh := (h.region t (right_mem_Icc.mpr h.time)).tidal hl
  apply hh.trans
  have hb : (28:ℝ) ≤ 28+(t-T) := le_add_of_nonneg_right hl
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hb 3]

/-- The relative position of the bound pair passes every horizontal bearing
within two units of physical time starting at any time after launch. -/
theorem Launch.short_sweep (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (hs : T ≤ s) (hk : 0 < horiz L L) :
    ∃ t ∈ Icc s (s+2), det L (pair (f t)) = 0 ∧ 0 < horiz L (pair (f t)) := by
  by_contra hn
  obtain ⟨c,hc,hg⟩ := h.fixed_sign H
  have hj : -c = 1 ∨ -c = -1 := by rcases hc with rfl|rfl <;> norm_num
  let p₀ := fun a => Anomaly.reading (-c) (axis L) (pair (f a)) (pair (deriv f a))
  have hb (t : ℝ) (ht : T ≤ t) : -(π+1) < p₀ t ∧ p₀ t < π+1 :=
    (bound (h.continue (h.forever H ht) ht)).range _ _
  have hi : p₀ s - 21/5*s ≤ p₀ (s+2) - 21/5*(s+2) := by
    apply increase (p₀:=fun t => p₀ t - 21/5*t) (by linarith)
    intro t ht
    have he := hs.trans ht.1
    have hh := h.continue (h.forever H he) he
    have hr : 1/6 ≤ -c*det (pair (f t)) (pair (deriv f t)) := by
      rw [neg_mul,←mul_neg]
      exact hg t he
    obtain ⟨w,hw,hd⟩ := reading_rate (v:=fun t => pair (deriv f t))
      (bound hh) hh.pair_motion.1 hh.pair_motion.2 hk hj hr (fun a => hn ⟨t,ht,a⟩)
    refine ⟨_,hw.sub ((hasDerivAt_id' t).const_mul (21/5)),?_⟩
    linarith only [hd,hh.tide_ceiling]
  linarith only [hi,hb s hs,hb (s+2) (by linarith),Real.pi_lt_d4]

end Burrau

end ThreeBody.Space
