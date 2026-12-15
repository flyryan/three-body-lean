module

public import ThreeBody.SpaceFlyoutIntegral

/-! # Exterior velocity and pair angular momentum through any number of contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- The remaining spin error is bounded by this constant divided by
the square of the current clearance. -/
def angularCost (M : Masses) (L v : ℝ) := M.G*M.m₁*L^2/v

lemma angularCost_pos (M : Masses) (hL : 0 < L) (hv : 0 < v) : 0 < angularCost M L v :=
  div_pos (mul_pos (mul_pos M.grav M.h₁) (sq_pos_of_pos hL)) hv

theorem Tail.spin_limit (i : Tail M e L D f T v) (H : Flight M e D f) :
    ∃ J : E, Tendsto (turn f) atTop (𝓝 J) ∧
      ∀ t ≥ T, ‖J - turn f t‖ ≤ angularCost M L v / clearance M L f t^2 := by
  have ha := mul_pos (mul_pos two_pos (mul_pos M.grav M.h₁)) (sq_pos_of_pos i.pos)
  obtain ⟨J,hJ,h⟩ := power_tail (T:=T) (m:=turn f) (n:=2) (by decide) ha i.pace
    (fun _ ht => i.positive ht) i.widen (fun _ ht => (i.speed _ ht).le)
    (fun _ ht => i.clear_rate H ht) (fun _ ht => ⟨_,turn_rate H (i.future ht) (i.apart ht),
      torque_bound M (i.positive ht) (i.clear ht) (i.short _ ht).le⟩)
  refine ⟨J,hJ,fun t ht => (h t ht).trans (le_of_eq ?_)⟩
  unfold angularCost
  norm_num
  ring

theorem Tail.velocity_limit (i : Tail M e L D f T v) (H : Flight M e D f) :
    ∃ V : E, Tendsto (deriv (jacobi M f)) atTop (𝓝 V) ∧ v ≤ ‖V‖ ∧
      ∀ t ≥ T, ‖V - deriv (jacobi M f) t‖ ≤
        Detection.gravity M / (v*clearance M L f t) := by
  obtain ⟨V,hV,h⟩ := power_tail (T:=T) (m:=deriv (jacobi M f)) (n:=1) (by decide)
    (positive_gravity M) i.pace (fun _ ht => i.positive ht) i.widen
    (fun _ ht => (i.speed _ ht).le) (fun _ ht => i.clear_rate H ht)
    (fun _ ht => ⟨_,Ejection.spectator_law H (i.future ht) (i.apart ht),
      pull_bound (i.positive ht) (i.clear ht)⟩)
  refine ⟨V,hV,?_,by simpa using h⟩
  apply ge_of_tendsto hV.norm
  filter_upwards [eventually_ge_atTop T] with t ht
  have hr : 0 < ‖jacobi M f t‖ := i.pos.trans (sub_pos.mp (i.positive ht))
  exact (i.speed t ht).le.trans ((le_abs_self _).trans (Early.projection _ _ hr))

lemma Tail.apart_limit (i : Tail M e L D f T v) :
    Tendsto (fun t => separation (f t)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ i.widen
  filter_upwards [eventually_ge_atTop T] with t ht
  exact i.clear ht

lemma Outcome.tail (h : Outcome D f) (H : Journey M e D f) :
    ∃ T L v, Tail M e L D f T v := by
  obtain ⟨T,hT,hc⟩ := (observed_iff H).mp h
  obtain ⟨v,_,i⟩ := hc.departure H hT
  exact ⟨T,_,v,i⟩

/-- A joint conclusion, even if no eventual ordinary interval exists. -/
theorem Outcome.limits (h : Outcome D f) (H : Journey M e D f) :
    ∃ V J : E, Tendsto (deriv (jacobi M f)) atTop (𝓝 V) ∧
      Tendsto (turn f) atTop (𝓝 J) ∧ 0 < ‖V‖ ∧ 2*e < outerMass M*‖V‖^2 := by
  obtain ⟨_,_,_,i⟩ := h.tail H
  obtain ⟨V,hV,hv,_⟩ := i.velocity_limit H.toFlight
  obtain ⟨J,hJ,_⟩ := i.spin_limit H.toFlight
  exact ⟨V,J,hV,hJ,i.pace.trans_le hv,i.extra.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.pace.le hv 2) (outer_pos M).le)⟩

end BoundedPair
end Tidal

end ThreeBody.Space
