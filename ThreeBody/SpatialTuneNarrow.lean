module

public import ThreeBody.SpatialTuneHorizon
public import ThreeBody.SpaceFlyoutKickBounds

/-! # A rational interval of launches with repeated misses below ten to the minus eighteen -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace CloseExample

def band : Set ℝ := Icc (-(18051/10^10)) (-(18050/10^10))
theorem unitLine : Curve (fun _ => 1) := Curve.constant le_rfl

lemma small (h : k ∈ band) : |k| ≤ 1/100 := by
  rw [abs_le];constructor <;> linarith only [h.1,h.2]

lemma negative (h : k ∈ band) :
    mass.energyOf initial (Tilt.velocity 1 k) < -(2/3) := by
  have he := pow_le_pow_left₀ (abs_nonneg k) (small h) 2
  rw [sq_abs] at he
  rw [Tilt.energy]
  linarith only [he,Tilt.launch_cost]

lemma offset (h : k ∈ band) :
    99/10^11 < unitLine.tuned-k ∧ unitLine.tuned-k < 19/10^10 := by
  obtain ⟨hl,hu⟩ := Tilt.Kick.unit unitLine.aims
  constructor <;> linarith only [hl,hu,h.1,h.2]

lemma lower (h : k ∈ band) (F : Sweep 1 k) (ht : 0 ≤ t) :
    2/10^19 < lengthAt F.f t := by
  have hu := (offset h).1
  have hm := unitLine.below (k:=k) (by linarith only [hu])
  apply lt_of_lt_of_le _ (unitLine.always F ht)
  rw [hm]
  linarith only [pow_le_pow_left₀ (by norm_num) hu.le 2]

lemma upper (h : k ∈ band) (F : Sweep 1 k) :
    ∀ᶠ t in Average.minima F.f, lengthAt F.f t < 1/10^18 := by
  obtain ⟨_,hh,_,hj⟩ := (unitLine.catalog F).late
  refine hh.eventually (gt_mem_nhds (show liminf (lengthAt F.f) atTop < 1/10^18 from ?_))
  obtain ⟨hl,hu⟩ := offset h
  have ha := pow_le_pow_left₀ (by linarith only [hl]) hu.le 2
  linarith only [ha,hj]

theorem approaches (h : k ∈ band) (F : Sweep 1 k) (T : ℝ) :
    ∃ t > T, RadialPhase.Low (lengthAt F.f) t ∧ lengthAt F.f t < 1/10^18 := by
  have := F.unbounded
  have he := (eventually_gt_atTop (max 0 T)).filter_mono
    (Average.minima_top (f:=F.f))
  obtain ⟨t,ht,hm,hl⟩ := (he.and (Average.at_minima.and (upper h F))).exists
  have h₀ := (le_max_left _ _).trans_lt ht
  refine ⟨_,(le_max_right _ _).trans_lt ht,?_,hl⟩
  obtain ⟨n,rfl⟩ := (F.all_dates h₀).mp hm
  exact F.physical_low n

end CloseExample

end Tidal.Shooting.Slow

end ThreeBody.Space
