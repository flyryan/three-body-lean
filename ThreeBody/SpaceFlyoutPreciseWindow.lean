module

public import ThreeBody.SpaceFlyoutPreciseRuler
public import ThreeBody.SpaceFlyoutPreciseMeasure

/-! # Linear locator for twenty-four successive late minima -/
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
def center (n : ℕ) : ℝ := 3117652/100 + 15615/10000*((n:ℝ)-19639)

def district (n : ℕ) : Prop := 19628 ≤ n ∧ n ≤ 19651

lemma district_lower (h : district n) : 30000 ≤ center n-6/1000 := by
  have hl : 19628 ≤ (n:ℝ) := by exact_mod_cast h.1
  unfold center
  linarith only [hl]

set_option maxHeartbeats 700000 in
lemma district_mark (h : district n) : Mark n (center n-6/1000) (center n+6/1000) := by
  have hl : 19628 ≤ (n:ℝ) := by exact_mod_cast h.1
  have hu : (n:ℝ) ≤ 19651 := by exact_mod_cast h.2
  have hc := district_lower h
  have hx : 0 < center n - 6/1000 := by linarith
  have hy : 0 < center n + 6/1000 := by linarith
  have hl' := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hu' := sq_nonneg ((n:ℝ)-19639)
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · unfold latest slopeHi bend
    set r := center n - 6/1000 with he
    field_simp
    rw [he]
    unfold center
    linarith only [hl,hu,hl',hu']
  · unfold earliest slopeLo bend
    set r := center n + 6/1000 with he
    field_simp
    rw [he]
    unfold center
    linarith only [hl,hu,hl',hu']

theorem locate (H : Focus p k) (h : district n) :
    |Moments.track F (F.tick n)-center n| ≤ 6/1000 := by
  have h' := fixed_range F H.initial H.speed (district_mark h)
  exact abs_le.mpr ⟨by linarith only [h'.1],by linarith only [h'.2]⟩

end Tidal.Shooting.Precise

end ThreeBody.Space
