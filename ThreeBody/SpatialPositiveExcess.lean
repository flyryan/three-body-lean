module

public import ThreeBody.SpatialPositiveCriterion
public import ThreeBody.SpatialRadialEnd
public import ThreeBody.RadialSeriesKinetic

/-! # What happens at the earliest possible time -/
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

open RadialTime

/-- At equality in the time bound the physical kinetic equality holds
at every regular sample of the collision clock, including its origin. -/
theorem forced_excess (H : Run M e z) (he : 0 ≤ e) (hc : Clear z 0)
    (hs : ∀ S ∈ lifetime M e z, S ≤ initialTime e (inertia M (z 0)) (-radial (z 0)))
    (ht : 0 ≤ t) (hg : Clear z t) :
    excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t))) = 0 := by
  have hb : BddAbove (lifetime M e z) := ⟨_,hs⟩
  have h := H.total hb hc
  have h₀ : M.energyOf (orbit M e z 0) (Space.speed M e z 0) = e := by
    rw [H.starts.1,H.starts.2,(H.valid 0).energyOf hc]
  have h₁ := he.trans_eq h₀.symm
  have heq : tip M e z = earliest M (orbit M e z 0) (Space.speed M e z 0) := by
    rw [from_data h h₁,h₀,H.starts.1,H.starts.2,Masses.inward,(H.valid 0).radial_eq hc]
    exact le_antisymm (csSup_le ⟨0,at_zero M e z⟩ hs) (finite_window H he hc hb).1
  have hv := (fastest_kinetic h h₁).mp heq _ ⟨H.clock_nn ht,H.below_tip hb t⟩
  rw [inside (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩),
    (H.sync t).1,(H.sync t).2] at hv
  have hn := hv ((H.valid t).ordinary.mpr hg)
  rw [(H.valid t).radial_eq hg] at hn
  change (radial (z t))^2 = inertia M (z t) * M.spread (vel M (z t)) at hn
  have hi := inertia_pos H t
  rw [excess,RadialTime.speed,div_pow,Real.sq_sqrt hi.le,hn,
    mul_div_cancel_left₀ _ hi.ne',sub_self]

end PositiveTime

end Horizon

end ThreeBody.Space
