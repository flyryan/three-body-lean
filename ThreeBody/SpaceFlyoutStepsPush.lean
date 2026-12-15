module

public import ThreeBody.SpaceFlyoutStepsDirection

/-! # A quantitative positive torque above radius one hundredth -/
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

lemma torque_floor (hr : 0 < R) (hs : 0 < s) (hr' : R ≤ 51/50*s)
    (ht : 0 ≤ r) (ha : 2/5*r*s ≤ a) (hb : 3/5*r*s ≤ b)
    (hc : 2 ≤ c) (hw : h*R^3 = (a/R)*(b/R)*c) :
    2/5*r^2/s^3 ≤ h := by
  have he : h*R^5 = a*b*c := by calc
    _ = (h*R^3)*R^2 := by ring
    _ = _ := by rw [hw]; field_simp
  have he' : (2/5*r*s)*(3/5*r*s)*2 ≤ h*R^5 := by
    rw [he]
    have : 0 ≤ a := (by positivity : 0 ≤ 2/5*r*s).trans ha
    have : 0 ≤ b := (by positivity : 0 ≤ 3/5*r*s).trans hb
    gcongr
  rw [←mul_le_mul_iff_left₀ (pow_pos hr 5)]
  apply le_trans _ he'
  calc
    _ ≤ 2/5*r^2/s^3*(51/50*s)^5 := by gcongr
    _ ≤ _ := by field_simp; nlinarith only [sq_nonneg r]

lemma drive_floor (ht : 0 ≤ t) (hr : 1/100 ≤ lengthAt F.f t) :
    2/5*lengthAt F.f t^2/(500+p*t)^3 ≤ drive (F.f t) := by
  have hs := F.trial.scale_pos ht
  have hv := F.trial.tail.apart ht
  have hx := narrow F ht hr
  have hy : ‖jacobi mass F.f t - (500+p*t) • axis‖ ≤ (500+p*t)/32 :=
    (F.trial.outer_direction ht).trans (by linarith only [hs])
  have h₀ : 0 < lengthAt F.f t := lt_of_lt_of_le (by norm_num) hr
  obtain ⟨hd,he⟩ := oblique h₀ hs hx hy
  obtain ⟨hl,hu⟩ := size_control F ht
  have hb : 0 < size (F.f t) := by linarith only [hl]
  have hm := (model hv hl (F.trial.short ht)).tidal
  have hl₁ : 0 < ‖(F.f t).2.1-(F.f t).1‖ := (lt_min_iff.mp hv).1
  have hl₂ : 0 < ‖(F.f t).2.2-(F.f t).1‖ := (lt_min_iff.mp hv).2
  have hq : ‖(F.f t).2.1-(F.f t).1‖^2 - ‖(F.f t).2.2-(F.f t).1‖^2 =
      2 * quad (F.f t) := by rw [plus_sq,minus_sq];ring
  apply torque_floor hb hs hu h₀.le hd.le he.le
    (show 2 ≤ factorQ (plus (F.f t)) (minus (F.f t)) by linarith only [(abs_le.mp hm).1])
  rw [drive,torque_identity]
  exact factor_identity hl₁ hl₂ hb hq _

end Tidal.Shooting.Steps

end ThreeBody.Space
