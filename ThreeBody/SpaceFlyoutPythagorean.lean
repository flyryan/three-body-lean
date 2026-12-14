module

public import ThreeBody.SpaceFlyoutGate
public import ThreeBody.SpaceFlyoutPotential
public import ThreeBody.SpaceFlyoutBridge

/-! # Escape of the lightest mass in the 36, 77, 85 system -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

/-- Time and space both refer to the unscaled physical system. -/
lemma Route.arrive (h : Route firstBox finalBox) (hp : Perturbed Q V)
    (H : MaximalFlight system Q V D F) :
    (∀ t ∈ Icc (0:ℝ) 67, t ∈ D ∧ Apart (F t) (1/1000)) ∧
      ‖F 67-realize finalBox.q‖ ≤ (1/10000:ℚ) ∧
      ‖deriv F 67-realize finalBox.v‖ ≤ (1/10000:ℚ) := by
  obtain ⟨hb,hc⟩ := h.flight H (hp.at_start H)
  change ∀ t ∈ Icc ((0:ℚ):ℝ) ((67:ℚ):ℝ), _ at hc
  have hh := hb.close
  rw [Holds,show (finalBox.time:ℝ) = 67 by norm_num [finalBox]] at hh
  exact ⟨by simpa only [Rat.cast_zero,Rat.cast_ofNat] using hc,hh⟩

theorem Route.leave (h : Route firstBox finalBox) (hp : Perturbed Q V)
    (H : MaximalFlight system Q V D F) :
    Flyout.Ray system 67 (1/1000) (1/324) 14 57 4 F D := by
  obtain ⟨hc,hq,hv⟩ := h.arrive hp H
  obtain ⟨hs,hh⟩ := escape_values hq hv
  exact Flyout.ray_of_leg H hp.energy (by norm_num) (by norm_num) le_rfl hc hs
    (by norm_num [Flyout.floorRadius,system]) (by norm_num [Flyout.floorRadius,system]) hh

/-- The same mass is ejected in both directions of time. The other
pair cannot collide at any future or past time. This covers independent
perturbations of all nine positions and nine velocities. -/
theorem Route.spatial (h : Route firstBox finalBox) (hp : Perturbed Q V) :
    ∃! F : ℝ → Triple3, Flyout.Permanent system 67 (1/1000) (1/324) 14 57 4 Q V F :=
  Flyout.permanent hp.ordinary (by norm_num) (by norm_num) (h.leave hp) (h.leave hp.neg)

/-- Exact 36–77–85 release from rest. -/
theorem Route.rest (h : Route firstBox finalBox) :
    ∃! F : ℝ → Triple3, Flyout.Permanent system 67 (1/1000) (1/324) 14 57 4 initial 0 F :=
  h.spatial Perturbed.base

end Newton.Pythagoras

end ThreeBody.Space
