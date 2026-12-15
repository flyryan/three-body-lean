module

public import ThreeBody.SpaceFlyoutMomentsVelocity

/-! # Finite logarithmic bounds for the exterior range -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
lemma log_comparison (hu : p ≤ 1000001/1000000) (hs : 0 ≤ s) :
    500+99397/100000*F.α s+299/100*log (track F s/500) ≤ track F s ∧
    track F s ≤ 500+99399/100000*F.α s+304/100*log (track F s/500) := by
  have hl := increase (p₀:=fun t => track F t-99397/100000*F.α t-299/100*log (track F t))
    hs (by
      intro t ht
      have hr := track_deriv F ht.1
      have hd : HasDerivAt F.α (F.radius t) t := F.ray.rate t ht.1
      refine ⟨_,(hr.sub (hd.const_mul _)).sub
        ((hr.log (track_pos F ht.1).ne').const_mul _),?_⟩
      apply le_of_le_of_eq (mul_nonneg (speed_log F hu ht.1).1 (F.size ht.1).1)
      ring)
  have hh := increase (p₀:=fun t => 99399/100000*F.α t+304/100*log (track F t)-track F t)
    hs (by
      intro t ht
      have hr := track_deriv F ht.1
      have hd : HasDerivAt F.α (F.radius t) t := F.ray.rate t ht.1
      refine ⟨_,((hd.const_mul _).add
        ((hr.log (track_pos F ht.1).ne').const_mul _)).sub hr,?_⟩
      apply le_of_le_of_eq (mul_nonneg (speed_log F hu ht.1).2 (F.size ht.1).1)
      ring)
  rw [track_zero,F.ray.start] at hl hh
  rw [log_div (track_pos F hs).ne' (by norm_num)]
  constructor <;> linarith only [hl,hh]

lemma log_lower (hr : 30000 ≤ R) : 4 ≤ log (R/500) := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -(1/40)+1)
    (Real.add_one_le_exp (-(1/40))) 160
  rw [←exp_nat_mul,show ((160:ℕ):ℝ)* -(1/40) = -(4:ℝ) by norm_num,exp_neg,
    le_inv_comm₀ (by norm_num) (exp_pos 4)] at hh
  rw [le_log_iff_exp_le (by linarith only [hr])]
  exact hh.trans (by norm_num;linarith only [hr])

lemma log_upper (hr : 0 < R) (hh : R ≤ 31750) : log (R/500) ≤ 21/5 := by
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/50+1)
    (Real.add_one_le_exp (1/50)) 210
  rw [←exp_nat_mul,show ((210:ℕ):ℝ)*(1/50) = 21/5 by norm_num] at hc
  rw [log_le_iff_le_exp (by positivity)]
  exact le_trans (by norm_num;linarith only [hh]) hc

end Tidal.Shooting.Moments

end ThreeBody.Space
