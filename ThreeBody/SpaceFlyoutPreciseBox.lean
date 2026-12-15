module

public import ThreeBody.SpaceFlyoutPreciseLocation
public import ThreeBody.SpaceFlyoutMomentsConsecutive

/-! # A common impulse interval gives a signed late pass test -/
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
def launchLow : ℝ := -(18031526/10^13)
def launchHigh : ℝ := -(18031516/10^13)
def middle : ℝ := -(18031521/10^13)
def offset : ℝ := 180361783139/10^17
def estimate (n : ℕ) : ℝ := reserve (center n)-offset
def zone : Set ℝ := Icc launchLow launchHigh

lemma sides : launchLow < middle ∧ middle < launchHigh := by
  norm_num [launchLow,middle,launchHigh]

lemma zone_m : middle ∈ zone := ⟨sides.1.le,sides.2.le⟩
lemma zone_l : launchLow ∈ zone := ⟨le_rfl,sides.1.le.trans sides.2.le⟩
lemma zone_h : launchHigh ∈ zone := ⟨sides.1.le.trans sides.2.le,le_rfl⟩

lemma zone_small (hk : k ∈ zone) : |k| ≤ 1/100000 := by
  obtain ⟨hl,hu⟩ := hk
  unfold launchLow at hl
  unfold launchHigh at hu
  rw [abs_le]
  constructor <;> linarith

lemma zone_allowed (hk : k ∈ zone) : |k| ≤ 1/100 :=
  (zone_small hk).trans (by norm_num)

/-- Sufficient input for all pass and count bounds on this launch interval. -/
structure Signal (p : ℝ) : Prop where
  one : 1 ≤ p
  top : p ≤ 1+3/10^10
  impulse : ∀ k ∈ zone, |target p k-k-offset| ≤ 47/10^17

namespace Signal
variable (H : Signal p)
include H

lemma narrow (hk : k ∈ zone) :
    4622/10^13 < target p k ∧ target p k < 4691/10^13 := by
  have h := abs_le.mp (H.impulse _ hk)
  unfold offset at h
  obtain ⟨hl,hu⟩ := hk
  unfold launchLow at hl
  unfold launchHigh at hu
  constructor <;> linarith only [hl,hu,h.1,h.2]

lemma focus (hk : k ∈ zone) : Focus p k := by
  have h := H.narrow hk
  refine ⟨zone_small hk,H.top,abs_le.mpr ?_⟩
  constructor <;> linarith only [h.1,h.2]

lemma fine (hk : k ∈ zone) : Fine (Curve.constant H.one) k := by
  let g := Curve.constant H.one
  have h := H.narrow hk
  have ha : g.tuned < k := g.limit.reflect (zone_allowed hk) g.result.1
    (by rw [g.result.2]; exact lt_trans (by norm_num : (0:ℝ) < 4622/10^13) h.1)
  have hh := (g.limit.growth (zone_allowed hk) g.result.1 ha.le).1
  rw [g.result.2,sub_zero] at hh
  refine ⟨ha,?_⟩
  have hp := H.one
  exact (mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ p) H.top 3)
    (by linarith only [hh,h.2] : k-g.tuned ≤ 1/10^9) (sub_nonneg.mpr ha.le)
      (by norm_num)).trans (by norm_num)

theorem signed (hk : k ∈ zone) (h : district n) :
    |measure n p k-(k-estimate n)| ≤ 9/10^16 := by
  obtain ⟨S⟩ := (Curve.constant H.one).pull (zone_allowed hk)
  have he := abs_le.mp (spin_location S (H.focus hk) h)
  have hi := abs_le.mp (H.impulse _ hk)
  unfold estimate
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hi.1,hi.2]

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
