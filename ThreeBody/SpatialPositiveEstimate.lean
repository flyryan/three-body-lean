module

public import ThreeBody.SpatialPositiveDyadic
public import ThreeBody.SpatialPositiveLevel

/-! # An automatically chosen energy approximation and a rational lower time -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

open Horizon.PositiveTime

def energyCap (p : Parameters) (Q V : Triple 3) :=
  (p.relative Q V)^2 / (2*p.size Q)

def estimate (p : Parameters) (Q V : Triple 3) (n : ℕ) :=
  p.energyStep Q V (p.energyCap Q V) n

def lowerTime (p : Parameters) (Q V : Triple 3) (n : ℕ) :=
  clockMin n (p.estimate Q V n) (p.size Q) |p.relative Q V|

theorem estimate_ok (h : Sundman.ordinary (embed Q))
    (he : p.energy Q V ≠ .lt) (hr : p.relative Q V ≠ 0) (n : ℕ) :
    0 ≤ (p.estimate Q V n:ℝ) ∧
    (p.estimate Q V n:ℝ) ≤ p.real.energyOf (embed Q) (embed V) ∧
    2*(p.estimate Q V n:ℝ)*p.real.spread (embed Q) <
      (p.real.relative (embed Q) (embed V))^2 := by
  have hi := p.ordinary_size h
  have hu : 0 < p.energyCap Q V := by unfold energyCap; positivity
  have hk := p.energyStep_lt Q V hu n
  rw [energyCap,lt_div_iff₀ (by positivity)] at hk
  refine ⟨?_, (energyStep_bounds (b := p.energyCap Q V) h
    ((p.nonnegative_iff V h).mp he) n).1,?_⟩
  · exact_mod_cast (p.energyStep_range Q V hu n).1
  rw [← p.relative_cast,← p.size_cast]
  have hh : 2*p.estimate Q V n*p.size Q < (p.relative Q V)^2 := by
    rw [mul_comm 2,mul_assoc]
    exact hk
  exact_mod_cast hh

lemma directed_sq (T r : ℚ) : directed T r ^2 = r^2 := by
  unfold directed
  split <;> simp

lemma directed_abs (hr : directed T r < 0) : |r| = -directed T r := by
  by_cases ht : 0 ≤ T
  · simp only [directed,ite_eq_left ht] at hr ⊢
    exact abs_of_neg hr
  · simp only [directed,ite_eq_right ht,neg_neg] at hr ⊢
    exact abs_of_pos (neg_neg_iff_pos.mp hr)

end ThreeBody.Exact.Parameters
