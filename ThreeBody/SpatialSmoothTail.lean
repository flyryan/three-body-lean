module

public import ThreeBody.SpatialSmoothFamily

/-! # Uniform bounds for the omitted part of every spin secant -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

lemma from_pair (G : Sweep p k) (U : Sweep q l)
    (hs : 0 ≤ s) (hb : Sweep.Matched G U b δ) :
    |(target p k-target q l)-(G.spin s-U.spin s)| ≤ 3*δ/runway 1 s := by
  have hr := (component _).trans
    (hb.joint.residual hs G.terminal_rate U.terminal_rate)
  apply hr.trans
  have hd := hb.joint.pos
  have hx : 0 < runway 1 s := (by norm_num : (0:ℝ) < 480).trans_le (runway_floor le_rfl hs)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*δ) hx
    (show runway 1 s ≤ runway b s from by
      unfold runway
      linarith only [mul_le_mul_of_nonneg_right hb.joint.speed hs]))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_self hd.le hb.joint.speed) (by norm_num))
    (hb.joint.positive hs).le

lemma small_tail (G : Sweep p k) (U : Sweep q l) (hs : 0 ≤ s) (hd : k ≠ l)
    (hv : |p-q| ≤ 3*|k-l|) :
    |(target p k-target q l)-(G.spin s-U.spin s)| ≤ 3*|k-l|/runway 1 s := by
  have he := abs_pos.mpr (sub_ne_zero.mpr hd)
  rcases le_total q p with h|h
  · exact from_pair G U hs (Sweep.match_pair G U h he le_rfl hv)
  rw [Sweep.swap (target p k) (target q l)]
  exact from_pair U G hs (Sweep.match_pair U G h he (abs_sub_comm _ _).le
    ((abs_sub_comm _ _).trans_le hv))

def finalSpin (φ : ℝ → ℝ) (k : ℝ) := target (φ k) k

lemma quot_diff (H : Curve φ) (hs : 0 ≤ s) {u : ℝ × ℝ} (hk : |u.1| ≤ 1/100)
    (hl : |u.2| ≤ 1/100) (hd : u.1 ≠ u.2) :
    ‖quot (finalSpin φ) u - quot (finiteSpin H s) u‖ ≤ 3/runway 1 s := by
  obtain ⟨G,hG⟩ := sample_eq H hk
  obtain ⟨U,hU⟩ := sample_eq H hl
  have hr := small_tail G U hs hd (H.shift hk hl)
  have hh : (sample H u.1 s).2.2 = G.spin s := by rw [hG];rfl
  have hi : (sample H u.2 s).2.2 = U.spin s := by rw [hU];rfl
  rw [quot,quot,finiteSpin,finiteSpin,hh,hi,←smul_sub,norm_smul,norm_inv,
    Real.norm_eq_abs,Real.norm_eq_abs,inv_mul_eq_div,div_le_iff₀
      (abs_pos.mpr (sub_ne_zero.mpr hd)),div_mul_eq_mul_div]
  exact hr

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
