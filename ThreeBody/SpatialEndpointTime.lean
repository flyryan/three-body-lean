module

public import ThreeBody.SpatialPositiveMarginal
public import ThreeBody.SpatialPositiveDecision
public import ThreeBody.SpatialRadialVerdict

/-! # Exact tests on rational initial data before solving for any trajectory -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

def staticFuture := d.spin h || (d.parameters h).lacksSpeed d.X d.V 0 ||
  (d.parameters h).marginal d.X d.V

theorem staticFuture_ok (H : d.Flight h D f) (ht : d.staticFuture h = true) :
    Ici 0 ⊆ D := by
  rw [staticFuture,Bool.or_eq_true,Bool.or_eq_true] at ht
  rcases ht with (hs|hs)|hs
  · obtain ⟨x,y,hxy⟩ := d.spin_ok h hs
    rw [fromTrio_ok,fromTrio_ok] at hxy
    rw [H.all x y hxy]
    exact subset_univ _
  · rw [Flight,d.parameters_ok h] at H
    exact Exact.Parameters.lacksSpeed_all (d.distinct h) hs H
  rw [Flight,d.parameters_ok h] at H
  exact Exact.Parameters.marginal_all (d.distinct h) hs H

theorem remaining (he : 0 ≤ d.initialEnergy h) (ht : d.staticFuture h = false) :
    let M := (d.system h).physical
    let X := Search.realize d.X
    let V := Search.realize d.V
    M.relative X V < 0 ∧ 2*M.energyOf X V*M.spread X < (M.relative X V)^2 := by
  rw [initialEnergy,d.parameters_ok h] at he
  rw [staticFuture,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at ht
  rw [d.parameters_ok h]
  exact Exact.Parameters.speed_remaining (d.distinct h) he ht.1.2

/-- The comparison time is only used in the two finite-date branches.
At zero energy this function reduces to a quotient of rationals. -/
noncomputable def firstDate :=
  if d.initialEnergy h < 0 then d.boundTime h
  else firstTime (d.system h).physical (Search.realize d.X) (Search.realize d.V)

theorem firstDate_pos (ht : d.staticFuture h = false) : 0 < d.firstDate h := by
  rw [firstDate]
  split
  · next he => exact Horizon.RadialTime.instant_pos (d.distinct h) he
  next he =>
    have hp := le_of_not_gt he
    obtain ⟨ha,hb⟩ := d.remaining h hp ht
    exact first_pos (d.distinct h) hp ha hb

theorem firstDate_iff (H : d.Flight h D f) (ht : d.staticFuture h = false) :
    d.firstDate h ∉ D ↔ (d.parameters h).atBound d.X d.V = true := by
  rw [d.alignment_sign h,firstDate]
  split
  · next he => exact Horizon.RadialTime.attained_iff (d.distinct h) he H
  next he =>
    have hp := le_of_not_gt he
    obtain ⟨ha,hb⟩ := d.remaining h hp ht
    exact attained_iff (d.distinct h) hp ha hb H

end Enclosures.Problem

end ThreeBody.Space
