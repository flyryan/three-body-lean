module

public import ThreeBody.SpatialMassBandRate

/-! # Bounds for converting position coordinates to physical lighter shares -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

lemma sq_scale (hp : 0≤x) (h : x≤y) (z : ℝ) : (x*z)^2≤(y*z)^2 := by
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h 2) (sq_nonneg _)

lemma shape_dist (g : Hot t (a*t)) (j : Hot u (b*u)) :
    (a-b)^2≤11000000*square (t-u) (a*t-b*u) := by
  have hx : b<450 := lt_of_mul_lt_mul_right
    (by linarith only [j.low,j.right] : b*u<450*u) j.pos.le
  have hp : 0<b := pos_of_mul_pos_left j.positive j.pos.le
  have h₁ := sq_scale (by norm_num) g.low (a-b)
  have h₂ := sq_scale hp.le hx.le (t-u)
  have h₃ : (t*(a-b))^2≤2*(a*t-b*u)^2+2*(b*(t-u))^2 := by
    linarith only [sq_nonneg (a*t-b*u+b*(t-u))]
  unfold square
  linarith only [h₁,h₂,h₃,sq_nonneg (t-u),sq_nonneg (a*t-b*u)]

lemma root_lo (ha : 250<a) : 31≤Real.sqrt (4*a-3) :=
  Real.le_sqrt_of_sq_le (by linarith only [ha])

lemma scale_identity (ha : 250<a) (hb : 250<b) :
    let x := Real.sqrt (4*a-3)
    let y := Real.sqrt (4*b-3)
    (toShare a-toShare b)*(x*y*(x+y))=2*(a-b) := by
  have hx := share_den (show 1<a by linarith only [ha])
  have hy := share_den (show 1<b by linarith only [hb])
  dsimp [toShare]
  field_simp
  linarith only [Real.sq_sqrt (show 0≤4*a-3 by linarith only [ha]),
    Real.sq_sqrt (show 0≤4*b-3 by linarith only [hb])]

lemma share_dist (ha : 250<a) (hb : 250<b) :
    784000000*(toShare a-toShare b)^2≤(a-b)^2 := by
  have hx := root_lo ha
  have hy := root_lo hb
  have hh : 56000≤Real.sqrt (4*a-3)*Real.sqrt (4*b-3)*
      (Real.sqrt (4*a-3)+Real.sqrt (4*b-3)) := by
    apply le_trans (b:=(31:ℝ)*31*(31+31)) (by norm_num)
    gcongr
  have hu := sq_scale (by norm_num) hh (toShare a-toShare b)
  rw [mul_comm _ (toShare a-toShare b),mul_comm _ (toShare a-toShare b),
    scale_identity ha hb] at hu
  linarith only [hu]

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
