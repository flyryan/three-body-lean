module

public import ThreeBody.SpaceFlyoutWaveBounds

/-! # Verified radii for the oscillator amplitudes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
namespace Orbit
variable {o : Orbit}
namespace Ready
variable {q : ℝ → ℂ} (L : o.Ready q k s)
include L

lemma scale_limits (h : o.Outgoing p k) (hs : 0 ≤ s) :
    99999/100000 ≤ o.scale s ∧ o.scale s ≤ 100001/100000 :=
  ell_bounds L.pos (scale_sq L.neg) (h.negative s hs)

lemma spin_small (h : o.Outgoing p k) (hs : 0 ≤ s) :
    |(conj (o.code q k s).u * (o.code q k s).v).im| ≤ 1/300000 := by
  have ht := L.pos
  rw [L.spin_part,abs_div,abs_of_pos (by positivity : 0 < 2*o.scale s),
    div_le_iff₀ (by positivity)]
  linarith only [(L.scale_limits h hs).1,h.angular s hs]

lemma distance_cap (h : o.Outgoing p k) (hs : 0 ≤ s) :
    (o.code q k s).Z ≤ (10001/5000000)*decay p s := by
  have hp := h.speed
  have hR := h.escape s hs
  have hh := L.scale_limits h hs
  rw [decay,mul_div_assoc',code]
  dsimp only
  apply div_le_div₀ (by norm_num) _ (by positivity) hR
  nlinarith [hh.1,hh.2,L.pos]

lemma envelope (h : o.Outgoing p k) (hs : 0 ≤ s) :
    Region (o.code q k s) p (decay p s) := by
  have hx := L.pos
  have he := (L.scale_limits h hs).1
  have ha := abs_le.mp (L.spin_small h hs)
  have hb := split_squares (o.code q k s)
  have hr := pace_bounds h.speed (L.scale_limits h hs) (h.rate s hs)
  refine ⟨h.speed,decay_pos h.speed hs,decay_le h.speed hs,L.scaled_two,
    ?_,?_,?_,?_,hr.1,hr.2,div_pos (pow_pos hx _) L.hR,L.distance_cap h hs⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hb.1,L.scaled_two]
    linarith only [ha.1]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hb.2,L.scaled_two]
    linarith only [ha.2]
  · change |3*k/(4*o.scale s)| ≤ _
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (by positivity : 0 < 4*o.scale s),div_le_iff₀ (by positivity)]
    linarith only [he,h.tuned]
  · rw [L.theta,L.balance,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/4),
      abs_of_pos hx,div_le_iff₀ hx]
    linarith only [he,h.tuned,h.angular s hs,abs_sub k (o.j s)]

end Ready

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
