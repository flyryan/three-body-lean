module

public import ThreeBody.SpaceFlyoutPreciseStretch

/-! # Separating the rapidly varying radial primitives from the tidal error -/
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
lemma radial_projection : ⟪base,modelField⟫ = 2/25 := by
  rw [modelField,inner_sub_right,real_inner_smul_right,project_base,
    real_inner_self_eq_norm_sq,base_norm]
  norm_num

lemma normal_projection : modelField = (2/25:ℝ) • base + (36/25:ℝ) • normal := by
  ext i
  fin_cases i <;> norm_num [modelField,axis,base,normal]

lemma response_exact (r d : ℝ) :
    reaction 2 (r • base) (d • base) (r • modelField) =
      (-(18/25)*r^2*d) • normal := by
  rw [reaction,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      radial_projection,real_inner_self_eq_norm_sq,base_norm,normal_projection]
  module

lemma response_sum (x y z a b c : E) :
    reaction 2 x y z - reaction 2 a b c =
      reaction 2 (x-a) y z + reaction 2 a (y-b) z + reaction 2 a b (z-c) := by
  simp only [reaction,inner_sub_right,inner_sub_left]
  module

variable (g : Trial p k D f) (hk : |k| ≤ 1/100000)
include g hk

lemma energy_flux (ht : 0 ≤ t) :
    |⟪impulse f t,stretch (f t)⟫ - 2/25*lengthAt f t*pairing f t| ≤
      32/100000*lengthAt f t := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  have h₁ := (abs_real_inner_le_norm (impulse f t-pairing f t • base) (stretch (f t))).trans
    (mul_le_mul (impulse_close g hk ht) (stretch_size g ht) (norm_nonneg _) (by norm_num))
  have h₂ := abs_real_inner_le_norm (pairing f t • base)
    (stretch (f t)-lengthAt f t • modelField)
  rw [norm_smul,Real.norm_eq_abs,base_norm,mul_one,inner_sub_right,
    real_inner_smul_left (r:=pairing f t) (x:=base) (y:=lengthAt f t • modelField),
    real_inner_smul_right,radial_projection] at h₂
  rw [inner_sub_left] at h₁
  have h := abs_le.mp (h₂.trans (stretch_radial g hk ht))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,h.1,h.2,hr]

lemma normal_flux (ht : 0 ≤ t) :
    ‖reaction 2 (pair (f t)) (impulse f t) (stretch (f t)) -
      (-(18/25)*lengthAt f t^2*pairing f t) • normal‖ ≤
      8/10000*lengthAt f t := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  rw [←response_exact,response_sum]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  have key (x y z : E) {a b c : ℝ}
      (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) :
      ‖reaction 2 x y z‖ ≤ 2*(a*b)*c := by
    have ha := (norm_nonneg _).trans hx
    have hb := (norm_nonneg _).trans hy
    apply (RadialPhase.reaction_bound (by norm_num) _ _ _).trans
    norm_num
    gcongr
  have h₀ : ‖lengthAt f t • base‖ ≤ 11/10 := by
    rw [norm_smul_of_nonneg hr,base_norm,mul_one];exact g.short ht
  have hr' : ‖lengthAt f t • base‖ ≤ lengthAt f t := by
    rw [norm_smul_of_nonneg hr,base_norm,mul_one]
  have hv : ‖pairing f t • base‖ ≤ 11/10 := by
    rw [norm_smul,Real.norm_eq_abs,base_norm,mul_one];exact g.radial ht
  apply (add_le_add (add_le_add
    (key _ _ _ (close_base g hk ht) (g.moderate ht) (stretch_size g ht))
    (key _ _ _ h₀ (impulse_close g hk ht) (stretch_size g ht)))
    (key _ _ _ hr' hv (stretch_close g hk ht))).trans
  linarith only [hr]

end Tidal.Shooting.Precise

end ThreeBody.Space
