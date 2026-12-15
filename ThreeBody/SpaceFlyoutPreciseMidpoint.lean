module

public import ThreeBody.SpaceFlyoutPreciseExact

/-! # A stable single closest pass in the interior of the strip -/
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
open _root_.ThreeBody.Space.Tidal.Shooting.Steps

def core : Set ℝ := {k | |k-middle| ≤ 1/10^16}

lemma contains_middle : middle ∈ core := by
  change |middle-middle| ≤ _
  rw [sub_self,abs_zero]
  norm_num

lemma included (hk : k ∈ core) : k ∈ zone := by
  have he := abs_le.mp (show |k-middle| ≤ 1/10^16 from hk)
  show k ∈ Icc _ _
  unfold launchLow launchHigh
  unfold middle at he
  constructor <;> linarith only [he.1,he.2]

namespace Signal
variable (H : Signal p)
include H

lemma mid_first (hk : k ∈ core) :
    measure 19639 p k ∈ Icc (-(1716/10^17)) (-(151/10^16)) := by
  have hs := abs_le.mp (H.signed (included hk) (n:=19639) (by constructor <;> decide))
  have he := abs_le.mp (show |k-middle| ≤ 1/10^16 from hk)
  norm_num [middle] at he
  norm_num [estimate,center,reserve,cruise,offset] at hs
  constructor <;> linarith only [he.1,he.2,hs.1,hs.2]

lemma mid_second (hk : k ∈ core) : 29/10^15 ≤ measure 19640 p k := by
  have hs := (abs_le.mp (H.signed (included hk) (n:=19640) (by constructor <;> decide))).1
  have he := (abs_le.mp (show |k-middle| ≤ 1/10^16 from hk)).1
  norm_num [middle] at he
  norm_num [estimate,center,reserve,cruise,offset] at hs
  linarith only [he,hs]

lemma mid_across (hk : k ∈ core) : Across (Curve.constant H.one) k 19639 := by
  let g := Curve.constant H.one
  have ha := zone_allowed (included hk)
  refine ⟨H.fine (included hk),by decide,?_,?_⟩
  · apply (g.finite 19640).reflect ha (g.index 19640).1
    rw [(g.index 19640).2]
    exact lt_of_lt_of_le (by norm_num) (H.mid_second hk)
  apply le_of_lt
  apply (g.finite 19639).reflect (g.index 19639).1 ha
  rw [(g.index 19639).2]
  exact lt_of_le_of_lt (H.mid_first hk).2 (by norm_num)

lemma mid_size (hk : k ∈ core) :
    lengthAt F.f (F.date 19639) ∈ Ioo (57/10^30) (74/10^30) := by
  have h := H.mid_first hk
  rw [F.measure_eq] at h
  have hu : F.reading 19639 ^ 2 ≤ (1716/10^17)^2 := by
    rw [←neg_sq]
    exact pow_le_pow_left₀ (by linarith only [h.2]) (by linarith only [h.1]) 2
  have hl : (151/10^16)^2 ≤ F.reading 19639 ^ 2 := by
    rw [←neg_sq (F.reading 19639)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [h.2]) 2
  have hb := (F.peri 19639).range
  constructor <;> linarith only [hb.1,hb.2,hu,hl]

lemma next_size (hk : k ∈ core) :
    2/10^28 < lengthAt F.f (F.date 19640) := by
  have h := H.mid_second hk
  rw [F.measure_eq] at h
  have hl := pow_le_pow_left₀ (by norm_num) h 2
  linarith only [(F.peri 19640).range.1,hl]

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
