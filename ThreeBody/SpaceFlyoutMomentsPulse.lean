module

public import ThreeBody.SpaceFlyoutMomentsLeg

/-! # A virial correction for the impulse on one complete pass -/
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
def corrected (m : ℝ) (s : ℝ) :=
  m^3*F.spin s + 3/25*A F.f (F.α s)

def density (m : ℝ) (s : ℝ) :=
  m^3*drive (F.f (F.α s)) + 3/25*(15/2-12*F.radius s^2+C F.f F.trial.leg.e (F.α s))

lemma corrected_rate (m : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (corrected F m) (density F m s * F.radius s) s := by
  convert! ((Steps.turn_rate F hs).const_mul (m^3)).add
    ((first_law F hs).const_mul (3/25)) using 1
  unfold density
  ring

lemma corrected_at (m : ℝ) (n : ℕ) :
    corrected F m (F.tick n) = m^3*Slow.measure n p k := by
  rw [corrected,F.measure_eq]
  have hz : A F.f (F.α (F.tick n)) = 0 := by
    change Kick.weight _ _ * F.radial (F.tick n) = 0
    rw [F.v_zero,mul_zero]
  rw [hz,mul_zero,add_zero]
  rfl

lemma density_bounds (hk : |k| ≤ 1/100000) (hn : 129 ≤ n)
    (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    89967/100000 ≤ density F (1008/1000*span p (F.date n)) s ∧
    density F (9939/10000*span p (F.date n)) s ≤ 90017/100000 := by
  have hh := (F.tick_nonneg n).trans hs.1
  exact instant_bounds (span_pos F.trial.fast (F.date_pos n).le) (block F hk hn hs)
    (scaled_torque F.trial hk (F.ray.nonneg hh)) (data F hk hh).error

lemma pulse (hk : |k| ≤ 1/100000) (hn : 129 ≤ n) :
    89967/100000*(F.date (n+1)-F.date n) ≤
      (1008/1000*span p (F.date n))^3*(Slow.measure (n+1) p k - Slow.measure n p k) ∧
    (9939/10000*span p (F.date n))^3*(Slow.measure (n+1) p k - Slow.measure n p k) ≤
      90017/100000*(F.date (n+1)-F.date n) := by
  have ht := (F.ticks (Nat.lt_succ_self n)).le
  have hl := increase (p₀:=fun t =>
      corrected F (1008/1000*span p (F.date n)) t-89967/100000*F.α t) ht (by
    intro t h
    have hs := (F.tick_nonneg n).trans h.1
    have hα : HasDerivAt F.α (F.radius t) t := F.ray.rate t hs
    refine ⟨_,(corrected_rate F _ hs).sub (hα.const_mul _),?_⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (density_bounds F hk hn h).1 (F.size hs).1))
  have hu := increase (p₀:=fun t =>
      90017/100000*F.α t-corrected F (9939/10000*span p (F.date n)) t) ht (by
    intro t h
    have hs := (F.tick_nonneg n).trans h.1
    have hα : HasDerivAt F.α (F.radius t) t := F.ray.rate t hs
    refine ⟨_,(hα.const_mul _).sub (corrected_rate F _ hs),?_⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (density_bounds F hk hn h).2 (F.size hs).1))
  rw [corrected_at,corrected_at] at hl hu
  rw [mul_sub ((1008/1000*span p (F.date n))^3),mul_sub ((9939/10000*span p (F.date n))^3)]
  unfold Sweep.date at *
  constructor <;> linarith only [hl,hu]

theorem swing (hk : |k| ≤ 1/100000) (hn : 129 ≤ n) :
    span p (F.date n)^3*(Slow.measure (n+1) p k - Slow.measure n p k) ∈
      Icc (1379/1000) (1441/1000) := by
  obtain ⟨hl,hu⟩ := pulse F hk hn
  have h := period F hk n
  constructor <;> linarith only [hl,hu,h.1,h.2]

end Tidal.Shooting.Moments

end ThreeBody.Space
