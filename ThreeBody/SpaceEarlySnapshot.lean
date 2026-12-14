module

public import ThreeBody.SpaceEarlyEnergy

/-! # A simple rational window at a trajectory-dependent time near 60.59. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
/-- In this window the orientation of the short edge is C−B. Both vertical
coordinates and vertical velocities may be nonzero. -/
structure Snapshot (P Z : Triple3) : Prop where
  x0 : pair P 0 ∈ Icc (-3359/10000:ℝ) (-3356/10000)
  x1 : pair P 1 ∈ Icc (1599/10000:ℝ) (1602/10000)
  x2 : |pair P 2| ≤ 1/10000
  y0 : away P 0 ∈ Icc (1629/1000:ℝ) (1630/1000)
  y1 : away P 1 ∈ Icc (4448/1000:ℝ) (4449/1000)
  y2 : |away P 2| ≤ 1/1000
  u0 : 5441/1000 ≤ pair Z 0
  u1 : -1583/1000 ≤ pair Z 1
  v0 : 1006/1000 ≤ away Z 0
  v1 : 2954/1000 ≤ away Z 1
  v2 : |away Z 2| ≤ 1/1000

namespace Snapshot

lemma short (h : Snapshot P Z) : ‖pair P‖ < 6/5 := by
  have he := Newton.norm_le_abs (pair P)
  rw [abs_of_neg (by linarith [h.x0.2] : pair P 0 < 0),
    abs_of_pos (by linarith [h.x1.1] : 0 < pair P 1)] at he
  linarith only [he,h.x0.1,h.x1.2,h.x2]

lemma distance (h : Snapshot P Z) : 4736/1000 ≤ ‖away P‖ ∧ ‖away P‖ ≤ 4740/1000 := by
  have ha := h.y0
  have hb := h.y1
  have hx : 0 ≤ away P 0 := by linarith [ha.1]
  have hy : 0 ≤ away P 1 := by linarith [hb.1]
  constructor
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [norm3]
    linarith only [pow_le_pow_left₀ (by norm_num) ha.1 2,pow_le_pow_left₀ (by norm_num) hb.1 2,
      sq_nonneg (away P 2)]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm3]
  have hz := pow_le_pow_left₀ (abs_nonneg _) h.y2 2
  rw [sq_abs] at hz
  linarith only [pow_le_pow_left₀ hx ha.2 2,pow_le_pow_left₀ hy hb.2 2,hz]

lemma speed (h : Snapshot P Z) : 3117/1000 ≤ radial P Z := by
  have ha := mul_le_mul h.y0.1 h.v0 (by norm_num) (by linarith [h.y0.1])
  have hb := mul_le_mul h.y1.1 h.v1 (by norm_num) (by linarith [h.y1.1])
  have hc := mul_le_mul h.y2 h.v2 (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at hc
  rw [radial,outward,le_div_iff₀ (by linarith [h.distance.1]),dot3]
  linarith only [ha,hb,(abs_le.mp hc).1,h.distance.2]

lemma rotation (h : Snapshot P Z) : 67/200 ≤ |turn P Z| := by
  have ha := mul_le_mul (neg_le_neg h.u1) (neg_le_neg h.x0.1)
    (by linarith [h.x0.2] : 0 ≤ -(pair P 0)) (by norm_num)
  have hb := mul_le_mul h.x1.1 h.u0 (by norm_num) (by linarith [h.x1.1])
  unfold turn det
  exact le_trans (by linarith only [ha,hb]) (neg_le_abs _)

end Snapshot

end Early

end Burrau

end ThreeBody.Space
