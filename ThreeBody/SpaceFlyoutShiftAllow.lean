module

public import ThreeBody.SpaceFlyoutShiftSelected

/-! # A finite test for realizable velocity tolerances -/
@[expose] public section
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
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Wave.Sparse Wave.Numerical Enclosures
namespace Probe
variable {n N i : ℕ} {lo hi q : ℚ} {ia ib ix : Ball} {z₀ : Wave.Numerical.Request}
  {F : Wave.Numerical.Formula} {w₀ : Query}

open Depth Depth.Demand
variable {u v : Wave.Numerical.Result}

/-- Every velocity between the rational endpoints is authorized when
the width test passes. Padding on either side can be added in advance. -/
def fits (v : Wave.Numerical.Result) (d lo : ℚ) : Bool :=
  decide (0 ≤ d ∧ 10000*(v.hi-v.lo+d)^2 ≤ lo)

lemma fits_ok (hs : fits u q lo = true) (hu : u.contains a)
    (hk : k ∈ Icc ((u.lo:ℝ)-q) ((u.hi:ℝ)+q)) (hl : (lo:ℝ) ≤ r) :
    10000*(a-k)^2 ≤ r := by
  obtain ⟨_,ht⟩ := of_decide_eq_true hs
  have hd : 10000*((u.hi:ℝ)-u.lo+q)^2 ≤ (lo:ℝ) := by exact_mod_cast ht
  have ha : |a-k| ≤ (u.hi:ℝ)-u.lo+q := by
    rw [abs_le]
    constructor <;> linarith only [hk.1,hk.2,hu.1,hu.2]
  apply le_trans _ (hd.trans hl)
  rw [←sq_abs (a-k)]
  gcongr

/-- One rational condition per branch. The input radius is in the
tangential coordinate k. The schedule for the remaining speed is fixed. -/
theorem rounded (h : prepare w₀ n N = some F)
    (hs : disjoint F w₀ n i lo hi = some (u,v)) (hr : r ∈ Icc (lo:ℝ) (hi:ℝ)) :
    (fits u q lo = true → ∀ k ∈ Icc ((u.lo:ℝ)-q) ((u.hi:ℝ)+q),
      asks w₀ (schedule w₀ k) k ∧ Selected (schedule w₀ k) k r True) ∧
    (fits v q lo = true → ∀ k ∈ Icc ((v.lo:ℝ)-q) ((v.hi:ℝ)+q),
      asks w₀ (schedule w₀ k) k ∧ Selected (schedule w₀ k) k r False) := by
  obtain ⟨hp,_,hm,_,g,hh⟩ := disjoint_ok h hs
  obtain ⟨a,b,hb,_,_,u₁,v₁⟩ := hh r hr
  have hp' := lt_of_lt_of_le (show (0:ℝ)<lo by exact_mod_cast hp) hr.1
  have hm' := hr.2.trans (show (hi:ℝ) ≤ (Shift.maximum:ℝ) by exact_mod_cast hm)
  constructor
  · intro hfit k hk
    obtain ⟨S,hS⟩ := hb.attained.1
    have hb' := selected g S hp' hm' hS (fits_ok hfit u₁ hk hr.1)
    rw [eq_true hb.left.2] at hb'
    exact ⟨respects (ready h).1 hb'.valid.2,hb'⟩
  intro hfit k hk
  obtain ⟨S,hS⟩ := hb.attained.2
  have hb' := selected g S hp' hm' hS (fits_ok hfit v₁ hk hr.1)
  rw [eq_false hb.right.2.not_gt] at hb'
  exact ⟨respects (ready h).1 hb'.valid.2,hb'⟩

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
