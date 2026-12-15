module

public import ThreeBody.SpaceFlyoutShiftHeat

/-! # Translate a requested limiting separation to a certified spin interval -/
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

/-- Enclose |J∞| from r=liminf |C-B|. A single auxiliary interval accounts
for uncertainty in the limiting energy. -/
def magnitude (n : ℕ) (lo hi : ℚ) : Ball :=
  let r := pack n lo hi
  let h := plus (point n (-2)) (margin n (53/10000000))
  sqrtBall n (times n r (plus (point n 4) (times n (point n 2) (times n h r))))

theorem magnitude_ok (S : Sweep p k)
    (h₁ : hi ≤ Shift.maximum) (hl : (lo:ℝ) ≤ r) (hu : r ≤ (hi:ℝ))
    (h₀ : Pass.final.distance S = r) :
    Holds n (magnitude n lo hi) |target p k| := by
  have hm := hu.trans (show (hi:ℝ) ≤ (Shift.maximum:ℝ) by exact_mod_cast h₁)
  have hk := small_launch S (h₀.trans_le hm)
  have hz := heat_bound S hk .final
  have hh := (point_ok n (-2)).add (margin_ok (q:=53/10000000) (x:=Pass.final.heat S + 2)
    (by push_cast; exact hz))
  have hr := pack_ok (n:=n) hl hu
  have hv := sqrt_ok (product_ok hr ((point_ok n 4).add (product_ok (point_ok n 2)
    (product_ok hh hr))))
  have he := (Pass.final_heat S).2.identity
  rw [h₀] at he
  refine convert_ball hv ?_
  push_cast
  rw [←Real.sqrt_sq_eq_abs (target p k),he]
  congr 1
  ring

def paired (F : Wave.Numerical.Formula) (w : Query) (n i : ℕ) (lo hi : ℚ) :
    Wave.Numerical.Result × Wave.Numerical.Result :=
  let a := magnitude n lo hi
  (report n (inverse F (w.input n) n (minus Wave.Numerical.zero a) i),
    report n (inverse F (w.input n) n a i))

theorem branches_ok (hw : w₀.valid = true)
    (hn : 0 < n) (hv : proposal ⟨sweep (w₀.input n) n,N⟩ = some F)
    (h₁ : hi ≤ Shift.maximum) (hl : (lo:ℝ) ≤ r) (hu : r ≤ (hi:ℝ))
    (S : Sweep (schedule w₀ k) k) (h₀ : Pass.final.distance S = r) (i : ℕ) :
    (target (schedule w₀ k) k < 0 → (paired F w₀ n i lo hi).1.contains k) ∧
    (0 < target (schedule w₀ k) k → (paired F w₀ n i lo hi).2.contains k) := by
  have hp := S.trial.fast
  have hk := small_launch S (h₀.trans_le (hu.trans (by exact_mod_cast h₁)))
  have hd := input_ok hw S.trial.small n
  have he := magnitude_ok (n:=n) S h₁ hl hu h₀
  constructor
  · intro h
    apply end_bounds
    exact inverse_ok hp hk hn hd hv (convert_ball ((zero_ok n).sub he)
      (by rw [abs_of_neg h,zero_sub,neg_neg])) i
  · intro h
    rw [abs_of_pos h] at he
    exact end_bounds (inverse_ok hp hk hn hd hv he i)

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
