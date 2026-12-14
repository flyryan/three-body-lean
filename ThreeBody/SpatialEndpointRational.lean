module

public import ThreeBody.SpatialEndpointDecision

/-! # An exact rational endpoint when the energy is zero -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

def parabolicDate :=
  let p := d.parameters h
  2*p.size d.X / (3*(-p.relative d.X d.V))

theorem zero_energy :
    (d.parameters h).energy d.X d.V = .eq ↔ d.initialEnergy h = 0 := by
  rw [initialEnergy,d.parameters_ok h]
  exact ((d.parameters h).ordinary_energy d.V (d.distinct h)).2.1

theorem rational_date (he : d.initialEnergy h = 0) (ht : d.staticFuture h = false) :
    d.firstDate h = (d.parabolicDate h : ℝ) := by
  have hp := he.ge
  have h₁ := (d.remaining h hp ht).1
  have h₂ : 0 < (d.system h).physical.spread (Search.realize d.X) := Sundman.size_pos (d.system h).physical (d.distinct h)
  rw [firstDate,ite_eq_right (not_lt.mpr hp),firstTime]
  unfold initialEnergy at he
  rw [he,Sundman.RadialSeries.parabolic h₂ (neg_pos.mpr h₁)]
  simp only [parabolicDate,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_neg,
    d.parameters_ok h,Exact.Parameters.size_cast,Exact.Parameters.relative_cast]
  rfl

theorem impact_zero (H : d.Flight h D f)
    (he : d.initialEnergy h = 0) (hc : d.outcome h = .impact) :
    D = Iio (d.parabolicDate h : ℝ) := by
  have ht := ((d.impact_iff h H).mp hc).1
  rw [d.impact_domain h H hc,ite_eq_right (not_lt.mpr he.ge),d.rational_date h he ht]

/-- A rational time *at* the parabolic deadline is safe unless the
central and velocity tests both pass. -/
theorem zero_cut (H : d.Flight h D f) (he : d.initialEnergy h = 0)
    (ht : d.staticFuture h = false) :
    0 < d.parabolicDate h ∧
    (d.outcome h = .impact ↔ (d.parabolicDate h : ℝ) ∉ D) ∧
    (d.outcome h = .beyond ↔ (d.parabolicDate h : ℝ) ∈ D) := by
  have hp := d.firstDate_pos h ht
  rw [d.rational_date h he ht] at hp
  exact ⟨by exact_mod_cast hp,by rw [d.impact_iff h H,d.rational_date h he ht,and_iff_right ht],
    by rw [d.beyond_iff h H,d.rational_date h he ht,and_iff_right ht]⟩

end Enclosures.Problem

end ThreeBody.Space
