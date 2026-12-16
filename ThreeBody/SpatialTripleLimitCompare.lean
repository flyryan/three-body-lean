module

public import ThreeBody.SpatialTripleLimitRates

/-! # A uniform bound up to a potential first exit -/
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

structure Nearby (G d : ℝ) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    : Prop extends Range G where
  data : MaximalFlight (masses G pos) Q V D f
  displacement : ‖Q-here‖≤d/16
  drift : ‖V-speed 1 0‖≤7*d/8
  small : 0<d

structure Tube (G d t : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  valid : t<date G
  scale : d≤(radius G t)^2/10
  interval : Icc 0 t ⊆ D
  safe : ∀ u∈Icc 0 t, ‖f u-fall G u‖≤d/radius G u

namespace Nearby
variable (h : Nearby G d Q V D f) (k : Tube G d t D f)
include h

lemma scale (ht : t<date G) (hd : d≤(radius G t)^2/10) (hs : s≤t) :
    d/radius G s ≤ radius G s/10 := by
  have hh := hs.trans_lt ht
  have he := h.toRange.anti hh ht hs
  rw [div_le_iff₀ (h.toRange.size_pos hh)]
  refine hd.trans ?_
  nlinarith only [pow_le_pow_left₀ (h.toRange.size_pos ht).le he 2]

include k

lemma edges_safe (hs : s∈Icc 0 t) : Edges (f s) (radius G s) :=
  edges (h.toRange.size_pos (hs.2.trans_lt k.valid))
    ((k.safe _ hs).trans (h.scale k.valid k.scale hs.2))

lemma speed_control :
    ∀ u∈Icc 0 t, ‖deriv f u-deriv (fall G) u‖≤vLimit G d u := by
  apply fence (g:=fun u => deriv f u-deriv (fall G) u)
  · rw [h.data.velocity.deriv,h.toRange.start_point.2,vLimit,h.toRange.start_radius,h.toRange.start_speed]
    simpa only [mul_one,one_pow] using h.drift
  intro u hu
  have ht := hu.2.trans_lt k.valid
  have hr := h.toRange.size_pos ht
  have hm := ((h.data.flight.laws _ (k.interval hu)).regular
    ((h.edges_safe k hu).ordinary hr)).2.2
  have he := ((h.toRange.physical ht).1.regular (h.toRange.physical ht).2).2.2
  have hb := h.toRange.growth ht h.small.le
  exact ⟨_,hb.2,_,hm.sub he,(field_bound h.pos hr (k.safe u hu)
    (h.scale k.valid k.scale hu.2)).trans hb.1⟩

lemma improve :
    ∀ u∈Icc 0 t, ‖f u-fall G u‖≤xLimit G d u := by
  apply fence (g:=fun u => f u-fall G u)
  · rw [h.data.position,h.toRange.start_point.1,xLimit,h.toRange.start_radius]
    have := h.small
    exact h.displacement.trans (le_add_of_nonneg_right (by positivity))
  intro u hu
  have ht := hu.2.trans_lt k.valid
  have hr := h.toRange.size_pos ht
  have hm := ((h.data.flight.laws _ (k.interval hu)).regular
    ((h.edges_safe k hu).ordinary hr)).2.1.hasDerivAt
  have he := ((h.toRange.physical ht).1.regular (h.toRange.physical ht).2).2.1.hasDerivAt
  exact ⟨_,h.toRange.rising ht,_,hm.sub he,h.speed_control k u hu⟩

end Nearby

end TripleLimit
end ThreeBody.Space
