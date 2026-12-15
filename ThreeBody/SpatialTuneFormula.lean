module

public import ThreeBody.SpatialTunePasses

/-! # A sharp quadratic law for the distance at a close pass -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

def gap (h j : ℝ) := j^2 / (2 + √(4+2*h*j^2))

lemma gap_cont : Continuous (fun x : ℝ × ℝ => gap x.1 x.2) := by
  unfold gap
  fun_prop (disch := intros; positivity)

structure Peri (h j r : ℝ) : Prop where
  band : h ∈ Icc (-(21/10)) (-(19/10))
  cap : |j| ≤ 11/1000
  short : r ∈ Icc (0:ℝ) (1/10)
  identity : j^2 = 4*r+2*h*r^2

namespace Peri
variable (G : Peri h b r)
include G

lemma exact_gap : r = gap h b := by
  have ht : 0 ≤ 2 + 2*h*r := by
    linarith only [mul_le_mul_of_nonneg_right G.band.1 G.short.1,G.short.2]
  have he : 4+2*h*b^2=(2+2*h*r)^2 := by rw [G.identity];ring
  rw [gap,he,Real.sqrt_sq ht,eq_div_iff (by positivity),G.identity]
  ring

lemma contact : r = 0 ↔ b = 0 := by
  rw [G.exact_gap,gap,div_eq_zero_iff]
  simp only [sq_eq_zero_iff,show 2+√(4+2*h*b^2) ≠ 0 by positivity,or_false]

lemma range : b^2/4 ≤ r ∧ r ≤ 251/1000*b^2 := by
  have ha := mul_le_mul_of_nonneg_right G.band.1 (sq_nonneg r)
  have hb := mul_le_mul_of_nonneg_right G.band.2 (sq_nonneg r)
  have hj := pow_le_pow_left₀ (abs_nonneg _) G.cap 2
  rw [sq_abs] at hj
  have hm : r ≤ 1/1000 := by
    linarith only [ha,hj,G.identity,mul_le_mul_of_nonneg_right G.short.2 G.short.1]
  constructor
  · linarith only [hb,G.identity,sq_nonneg r]
  linarith only [ha,G.identity,mul_le_mul_of_nonneg_right hm G.short.1,sq_nonneg b]

theorem correction :
    19/320*b^4 ≤ r-b^2/4 ∧ r-b^2/4 ≤ 1/15*b^4 := by
  constructor
  · linarith only [G.identity,mul_le_mul_of_nonneg_right G.band.2 (sq_nonneg r),
      pow_le_pow_left₀ (by positivity) G.range.1 2]
  linarith only [G.identity,mul_le_mul_of_nonneg_right G.band.1 (sq_nonneg r),
    pow_le_pow_left₀ G.short.1 G.range.2 2,show 0 ≤ b^4 by positivity]

end Peri

end Tidal.Shooting.Slow

end ThreeBody.Space
