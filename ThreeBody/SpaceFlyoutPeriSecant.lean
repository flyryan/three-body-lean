module

public import ThreeBody.SpaceFlyoutPeriSign

/-! # Uniform secant control for signed periapsis, including exact zero -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
namespace Value
variable (g : Value h j r x) (G : Value H J R y)
include g G

lemma radial : |r-R| ≤ (3/500)*|x-y| := by
  have hh : r-R=(x+y)*(x-y)/4 := by linarith only [g.square,G.square]
  have ha := add_le_add g.small G.small
  rw [hh,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [mul_le_mul_of_nonneg_right ((abs_add_le x y).trans ha) (abs_nonneg (x-y))]

lemma factor_sq_delta :
    |factor h r ^ 2 - factor H R ^ 2| ≤ 63/10000 * |x-y| + 1/60000 * |h-H| := by
  have ha : |h| ≤ 21/10 := abs_le.mpr ⟨g.peri.band.1,g.peri.band.2.trans (by norm_num)⟩
  have hu := mul_le_mul ha (g.radial G) (abs_nonneg _) (by norm_num)
  have hv := mul_le_mul_of_nonneg_left G.bounds.2 (abs_nonneg (h-H))
  rw [g.sq_factor,G.sq_factor,show 1+h*r/2-(1+H*R/2)=(h*(r-R)+(h-H)*R)/2 by ring,
    abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  have he := abs_add_le (h*(r-R)) ((h-H)*R)
  rw [abs_mul,abs_mul,abs_of_nonneg G.bounds.1] at he
  linarith only [hu,hv,he]

lemma factor_delta :
    |factor h r - factor H R| ≤ 1/250 * |x-y| + 1/100000 * |h-H| := by
  have hh := g.factor_sq_delta G
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos g.pos G.pos)] at hh
  have hm : 19/10 ≤ factor h r + factor H R := by linarith only [g.near.1,G.near.1]
  linarith only [hh,mul_le_mul_of_nonneg_left hm (abs_nonneg (factor h r-factor H R)),
    abs_nonneg (x-y),abs_nonneg (h-H)]

theorem discrepancy :
    |(x-y)-(j-J)| ≤ |x-y|/10000+|h-H|/1000000 := by
  have hh : (x-y)-(j-J) = (x-y)*(1-factor h r) + y*(factor H R-factor h r) := by
    rw [g.spin,G.spin];ring
  have hv := mul_le_mul G.small (G.factor_delta g) (abs_nonneg _) (by norm_num)
  rw [abs_sub_comm y x,abs_sub_comm H h] at hv
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr g.near.2)]
  have he : 1-factor h r ≤ 1/20000 := by linarith only [g.near.1]
  linarith only [hv,mul_le_mul_of_nonneg_left he (abs_nonneg (x-y)),abs_nonneg (x-y),
    abs_nonneg (h-H)]

theorem ordered (hj : J + |h-H|/1000000 < j) : y < x := by
  by_contra! ha
  have hh := g.discrepancy G
  rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hh
  linarith only [ha,hj,(abs_le.mp hh).1]

theorem inverse (hm : |h-H| ≤ |k-l|) (hj : |(j-J)-(k-l)| ≤ |k-l|/128) :
    |(x-y)-(k-l)| ≤ |k-l|/125 := by
  have hi := (abs_sub_le (x-y) (j-J) (k-l)).trans (add_le_add (g.discrepancy G) hj)
  linarith only [hi,hm,abs_sub_abs_le_abs_sub (x-y) (k-l),abs_nonneg (k-l)]

end Value

end Tidal.Shooting.Depth

end ThreeBody.Space
