module

public import ThreeBody.SpatialPositiveSums

/-! # Exact comparison with the required inward speed -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

open Horizon.PositiveTime
open Sundman (kappa)

def speedLevel (p : Parameters) (Q V : Triple 3) (b : ℚ) :=
  p.compareEnergy Q V (-b/p.size Q) 2

lemma ordinary_size (p : Parameters) (h : Sundman.ordinary (embed Q)) : 0 < p.size Q := by
  have hi := Sundman.size_pos p.real h
  rw [←p.size_cast] at hi
  exact_mod_cast hi

lemma nonnegative_iff (p : Parameters) (V : Triple 3) (h : Sundman.ordinary (embed Q)) :
    p.energy Q V ≠ .lt ↔ 0 ≤ p.real.energyOf (embed Q) (embed V) := by
  simpa [energy] using p.energy_lower V 0 h

theorem level_spec (p : Parameters) (V : Triple 3) (b : ℚ) (h : Sundman.ordinary (embed Q)) :
    let bound := guard (p.real.energyOf (embed Q) (embed V)) (kappa p.real)
      (p.real.spread (embed Q))
    (p.speedLevel Q V b = .gt ↔ (b:ℝ) < bound) ∧
    (p.speedLevel Q V b ≠ .lt ↔ (b:ℝ) ≤ bound) := by
  have hi := Sundman.size_pos p.real h
  have hg := sqrt_pos.mpr hi
  have H := p.ordinary_compare V (-b/p.size Q) 2 h
  dsimp only [speedLevel,Horizon.PositiveTime.guard]
  rw [H.2.2,Ne,H.1,not_lt]
  push_cast
  rw [p.size_cast]
  have hh : (2*p.real.energyOf (embed Q) (embed V) +
      - (b:ℝ)/p.real.spread (embed Q) + 2*kappa p.real/√(p.real.spread (embed Q))) *
      p.real.spread (embed Q) =
      2*p.real.energyOf (embed Q) (embed V)*p.real.spread (embed Q) +
      2*kappa p.real*√(p.real.spread (embed Q)) - b := by
    field_simp
    linear_combination -2*kappa p.real * Real.sq_sqrt hi.le
  constructor
  · rw [← mul_pos_iff_of_pos_right hi,hh,sub_pos]
  · rw [← mul_nonneg_iff_of_pos_right hi,hh,sub_nonneg]

end ThreeBody.Exact.Parameters
