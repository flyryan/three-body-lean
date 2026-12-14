module

public import ThreeBody.SpaceFlyoutMargins
public import ThreeBody.SpaceFlyoutCompare

/-! # Detection in the 36–77–85 family -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

open ThreeBody.Space.Burrau
open Tidal.Detection

theorem first_box_misses (hp : ‖Q-realize finalBox.q‖ ≤ (1/10000:ℚ)) :
    ¬ Tidal.Detection.Test system Q V := by
  intro h
  have hq := q_bounds hp
  have hr : 1233/100 ≤ innerRadius Q := hq.x1.1.trans
    (le_trans (le_abs_self _) (by simpa only [innerRadius,Real.norm_eq_abs] using PiLp.norm_apply_le (pair Q) 1))
  have hd : outerRadius system Q ≤ 58 := hq.outer_size.2
  linarith only [hr,hd,radius_obstruction h]

lemma detection_margins : Margins system (4*alternative.L) 421 alternative.v alternative.j := by
  constructor <;> norm_num [alternative,Tidal.gm,Tidal.Detection.gravity,Tidal.Detection.attraction,system,Masses.total]

/-- The six fixed inequalities need time to become conclusive. The same
trajectory already passes the adjustable test at time 67. -/
theorem Route.detection (hc : Route firstBox finalBox) (hp : Perturbed Q V)
    (H : MaximalFlight system Q V D F) :
    67 ∈ D ∧ ¬ Tidal.Detection.Test system (F 67) (deriv F 67) ∧
    ∀ t ≥ 162, t ∈ D ∧ Tidal.Detection.Test system (F t) (deriv F t) := by
  obtain ⟨ht,hq,_⟩ := hc.arrive hp H
  refine ⟨(ht 67 (by norm_num)).1,first_box_misses hq,fun t ht => ?_⟩
  apply detection_margins.after (hc.alternative_future hp H) (by linarith only [ht])
  have hR : 57 ≤ outerRadius system (F 67) := (q_bounds hq).outer_size.1
  rw [show alternative.v = 23/6 by rfl]
  linarith only [ht,hR]

end Newton.Pythagoras

end ThreeBody.Space
