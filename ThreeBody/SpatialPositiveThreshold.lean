module

public import ThreeBody.SpatialPositiveEnd
public import ThreeBody.SpatialPositiveTest
public import ThreeBody.SpatialPositiveSafety

/-! # Resolving equality at the speed threshold -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

theorem clocks_meet (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0)
    (h : (M.relative X V₀)^2 = guard (M.energyOf X V₀) (kappa M) (M.spread X)) :
    limitTime M X V₀ = firstTime M X V₀ := by
  have hi := Sundman.size_pos M hx
  have hf : effective (M.energyOf X V₀) (M.spread X) (M.relative X V₀) = kappa M := by
    rw [effective,h,guard,div_eq_iff (by positivity)]
    ring
  rw [limitTime,←hf,fitted_time he hi hd ((kappa_pos M).trans_eq hf.symm)]
  rfl

/-- At the exact speed threshold either the force and velocity tests
both pass and the lower time is exact, or every future time exists. -/
theorem threshold (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0)
    (h : (M.relative X V₀)^2 = guard (M.energyOf X V₀) (kappa M) (M.spread X))
    (H : MaximalFlight M X V₀ D f) :
    Ici 0 ⊆ D ↔ ¬ RadialTime.Aligned M X V₀ := by
  have hi := Sundman.size_pos M hx
  have hk := kappa_pos M
  have hb : 2*M.energyOf X V₀*M.spread X < (M.relative X V₀)^2 := by
    rw [h,guard]
    exact lt_add_of_pos_right _ (by positivity)
  rw [← one_time hx he H (clocks_meet hx he hd h).le]
  exact survives_iff hx he hd hb H

/-- A weak speed inequality suffices for all nonaligned starts. -/
theorem weak_deficit (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (h : (min 0 (M.relative X V₀))^2 ≤ guard (M.energyOf X V₀) (kappa M) (M.spread X))
    (hn : ¬ RadialTime.Aligned M X V₀) (H : MaximalFlight M X V₀ D f) :
    Ici 0 ⊆ D := by
  rcases h.eq_or_lt with hh|hh
  · have hd : M.relative X V₀ < 0 := by
      by_contra! hp
      rw [min_eq_left hp,zero_pow (by decide)] at hh
      exact (guard_pos he (kappa_pos M) (Sundman.size_pos M hx)).ne hh
    rw [min_eq_right hd.le] at hh
    exact (threshold hx he hd hh H).mpr hn
  intro t ht
  have h₀ : 0 ≤ t := ht
  apply (guard_safe (T := t) hx he _ le_rfl).reached hx H
  simpa [signedRate,h₀] using hh

end PositiveTime

end Horizon

end ThreeBody.Space
