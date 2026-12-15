module

public import ThreeBody.SpatialTuneDetuning

/-! # A signed square root of the minimum, regular through collision -/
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
/-- The small apsis of the osculating Kepler orbit has signed depth z.
Its actual separation is z²/4, with the orientation of z given by j. -/
def factor (h r : ℝ) := √(1 + h*r/2)
def signedRoot (h j : ℝ) := j / factor h (gap h j)

structure Value (h j r z : ℝ) : Prop where
  peri : Peri h j r
  link : z = signedRoot h j

namespace Value
variable (g : Value h j r x)
include g

lemma bounds : 0 ≤ r ∧ r ≤ 1/30000 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) g.peri.cap 2
  rw [sq_abs] at hh
  exact ⟨g.peri.short.1,by linarith only [hh,g.peri.range.2]⟩

lemma near : 1 - 1/20000 ≤ factor h r ∧ factor h r ≤ 1 := by
  have hm := mul_le_mul_of_nonneg_right g.peri.band.1 g.bounds.1
  have hp := mul_le_mul_of_nonneg_right g.peri.band.2 g.bounds.1
  obtain ⟨hl,hu⟩ := g.bounds
  rw [factor]
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith only [hu,hm]
  · exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hl,hp]⟩

lemma pos : 0 < factor h r := by linarith only [g.near.1]

lemma sq_factor : (factor h r)^2 = 1+h*r/2 := by
  rw [factor,Real.sq_sqrt]
  linarith only [g.bounds.2,mul_le_mul_of_nonneg_right g.peri.band.1 g.bounds.1]

lemma spin : j = x * factor h r := by
  have he := g.link
  rw [signedRoot,←g.peri.exact_gap,eq_div_iff g.pos.ne'] at he
  exact he.symm

lemma square : x^2 = 4*r := by
  have hh := g.peri.identity
  rw [g.spin,mul_pow] at hh
  apply mul_right_cancel₀ (pow_ne_zero 2 g.pos.ne')
  rw [g.sq_factor] at hh ⊢
  linarith only [hh]

lemma small : |x| ≤ 3/250 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,g.square]
  linarith only [g.bounds.2]

lemma vanish : x = 0 ↔ j = 0 := by
  rw [g.spin,mul_eq_zero,or_iff_left g.pos.ne']

lemma sign : 0 < x ↔ 0 < j := by
  rw [g.spin,mul_pos_iff_of_pos_right g.pos]

lemma error : |x-j| ≤ 1/1000000 := by
  rw [g.spin,←mul_one x,show x*1-x*1*factor h r = x*(1-factor h r) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr g.near.2)]
  exact (mul_le_mul g.small (show 1-factor h r ≤ 1/20000 by linarith only [g.near.1])
    (sub_nonneg.mpr g.near.2) (by norm_num)).trans (by norm_num)

end Value

end Tidal.Shooting.Depth

end ThreeBody.Space
