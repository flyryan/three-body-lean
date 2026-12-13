module

public import ThreeBody.SpatialEnergyComparison
public import ThreeBody.SpatialQuadraticTest
public import ThreeBody.SpatialDirectionalTable

/-! # Deciding the size test exactly from rational positions and velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Horizon Horizon.Shared

namespace Problem
variable (d : Problem) (h : d.Valid)

lemma distinct : d.Valid → Sundman.ordinary (Exact.embed d.X) := by
  intro hv
  exact (chart_covers hv).ordinary

def critical (I a : ℚ) := if I+a < 0 then a^2/I else -I-2*a

lemma critical_cast (I a : ℚ) : (critical I a:ℝ) = threshold I a := by
  unfold critical threshold
  have hh : (I:ℝ) + a < 0 ↔ I + a < 0 := by norm_cast
  by_cases h : I+a < 0
  · rw [ite_eq_left h,ite_eq_left (hh.mpr h)]
    push_cast
    rfl
  rw [ite_eq_right h,ite_eq_right (mt hh.mp h)]
  push_cast
  rfl

def shift (T : ℚ) :=
  let p := d.parameters h
  let a := critical (p.size d.X) (p.relative d.X d.V * T) / T^2
  (-(min (2*a) a))

/-- Compare using exact rational arithmetic and signs of sums of radicals.
The test makes no floating point choice at equality. -/
def protectedTime (T : ℚ) : Bool :=
  if T = 0 then true
  else decide ((d.parameters h).compareEnergy d.X d.V (d.shift h T) 0 = .gt)

lemma shift_cast (T : ℚ) :
    (d.shift h T:ℝ) =
      let M := (d.system h).physical
      let X := Search.realize d.X
      let V := Search.realize d.V
      let q := threshold (M.spread X) (M.relative X V * T) / (T:ℝ)^2
      (-(min (2*q) q)) := by
  dsimp only [shift]
  rw [d.parameters_ok h]
  simp only [Rat.cast_neg,Rat.cast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_ofNat,critical_cast,Exact.Parameters.size_cast,Exact.Parameters.relative_cast]
  rfl

theorem protected_iff (T : ℚ) :
    d.protectedTime h T = true ↔ 0 < estimated d h T := by
  have hi := Sundman.size_pos (d.system h).physical (chart_covers h).ordinary
  rw [protectedTime,estimated,predicted]
  split
  · next hz =>
    subst T
    simp [initialFloor,trough,hi]
  next hn =>
    rw [decide_eq_true_eq,coefficient_test hi (by exact_mod_cast hn)]
    rw [((d.parameters h).ordinary_compare d.V (d.shift h T) 0 (d.distinct h)).2.2]
    simp only [Rat.cast_zero,zero_mul,zero_div,add_zero,shift_cast,
      ← parameters_ok,sub_eq_add_neg]
    rfl

theorem protected_position {D : Set ℝ} {f : ℝ → Triple3}
    (H : d.Flight h D f) (T : ℚ) (ht : d.protectedTime h T = true) : (T:ℝ) ∈ D :=
  (predicted_safe ((d.protected_iff h T).mp ht)).reached (chart_covers h).ordinary H

theorem protected_table (T : ℚ) (ht : d.protectedTime h T = true)
    {ε : ℚ} (he : 0 < ε) :
    Serves d h T ε (directionalPlan d h T (estimated d h T) ε) :=
  quadratic_table h he ((d.protected_iff h T).mp ht)

end Problem

end ThreeBody.Space.Enclosures
