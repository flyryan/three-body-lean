module

public import ThreeBody.SpaceFlyoutStepsRates

/-! # Uniform bounds on the impulse between two consecutive minima -/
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
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

lemma spin_step (n : ℕ) :
    1/10000/(weight F n)^3 ≤ Slow.measure (n+1) p k - Slow.measure n p k := by
  have hh := (F.ticks (Nat.lt_succ_self n)).le
  have hi := increase (p₀:=fun u => 5000*(weight F n)^3*F.spin u - F.α u + u/4) hh (by
    intro u hu
    have hs := (F.tick_nonneg n).trans hu.1
    refine ⟨_,(((turn_rate F hs).const_mul _).sub (F.ray.rate u hs)).add
      ((hasDerivAt_id' u).div_const 4),?_⟩
    change 0 ≤ 5000 * weight F n ^ 3 * _ - F.radius u + 1/4
    linarith only [gain F hu])
  have ht := virial F (F.tick_nonneg n) hh (F.v_zero _) (F.v_zero _)
  rw [F.measure_eq,F.measure_eq]
  change 1/10000/(weight F n)^3 ≤ F.spin (F.tick (n+1)) - F.spin (F.tick n)
  rw [div_le_iff₀ (pow_pos (weight_pos F n) _)]
  linarith only [hi,ht.1,(frequency F n).1]

lemma spin_cap (n : ℕ) :
    |Slow.measure (n+1) p k - Slow.measure n p k| ≤ 16/weight F n^3 := by
  have hh := (F.ticks (Nat.lt_succ_self n)).le
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f:=F.spin)
    (f':=fun s => F.radius s * drive (F.f (F.α s))) (C:=4/weight F n^3)
    (a:=F.tick n) (b:=F.tick (n+1))
    (fun u hu => (turn_rate F ((F.tick_nonneg n).trans hu.1)).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).trans_le (turn_bound F (Ico_subset_Icc_self hu)))
    _ (right_mem_Icc.mpr hh)
  rw [F.measure_eq,F.measure_eq]
  change |F.spin (F.tick (n+1)) - F.spin (F.tick n)| ≤ _
  rw [←Real.norm_eq_abs]
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  have hw := weight_pos F n
  exact div_le_div_of_nonneg_right (by linarith only [(frequency F n).2]) (by positivity)

lemma heat_step (n : ℕ) : |thermal F (n+1)-thermal F n| ≤ 12/weight F n^3 := by
  have hh := (F.ticks (Nat.lt_succ_self n)).le
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f:=F.heat)
    (f':=fun s => (F.point s).dh) (C:=3/weight F n^3)
    (a:=F.tick n) (b:=F.tick (n+1))
    (fun u hu => (work_rate F ((F.tick_nonneg n).trans hu.1)).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).trans_le (energy_bound F (Ico_subset_Icc_self hu)))
    _ (right_mem_Icc.mpr hh)
  rw [←Real.norm_eq_abs]
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  have hw := weight_pos F n
  exact div_le_div_of_nonneg_right (by linarith only [(frequency F n).2]) (by positivity)

end Tidal.Shooting.Steps

end ThreeBody.Space
