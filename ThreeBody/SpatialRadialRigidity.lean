module

public import ThreeBody.SpatialRadialResidual

/-! # Radial velocity and a central acceleration are necessary for equality -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

def factor (M : Masses) (p : Phase) := radial p / inertia M p

def rate (M : Masses) (e : ℝ) (p : Phase) :=
  ((M.spread (vel M p)/2 + e) * tick M e p * inertia M p -
    radial p * (2 * radial p * tick M e p)) / (inertia M p)^2

lemma factor_rate (H : Run M e z) (hc : Clear z t) :
    HasDerivAt (fun u => factor M (z u)) (rate M e (z t)) t :=
  (radial_rate H hc).div (H.inertia_rate hc) (inertia_pos H t).ne'

/-- If the flight ends as early as allowed, every regular instant has a
velocity parallel to the entire centered configuration. -/
theorem no_excess (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (hs : ∀ S ∈ lifetime M e z, S ≤ duration ell (inertia M (z 0)) (radial (z 0)))
    (ht : 0 ≤ t) (hc : Clear z t) :
    excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t))) = 0 := by
  refine (excess_nonneg H ht hc).eq_or_lt.elim Eq.symm ?_
  intro hp
  obtain ⟨S,hS,hgt⟩ := beyond H hl he ht hc hp
  exact (hgt.not_ge (hs S hS)).elim

/-- Differentiate the velocity identity from the right at any regular sample. -/
theorem fixed_acceleration (H : Run M e z) (ht : 0 ≤ t) (hc : Clear z t)
    (h : ∀ u, 0 ≤ u → Clear z u → vel M (z u) = factor M (z u) • pos M (z u)) :
    tick M e (z t) • M.accel (pos M (z t)) =
      (factor M (z t)^2 * tick M e (z t) + rate M e (z t)) • pos M (z t) := by
  have hv : HasDerivAt (fun s => vel M (z s))
      (tick M e (z t) • M.accel (pos M (z t))) t :=
    (H.valid _).vel_deriv hc (H.raw t)
  have ha := ((factor_rate H hc).smul (H.position_rate t)).hasDerivWithinAt (s := Ici t)
  have he : (fun u => vel M (z u)) =ᶠ[𝓝[≥] t]
      (fun u => factor M (z u)) • (fun u => pos M (z u)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((clear_open H.full.cont).mem_nhds hc)] with u hu hu'
    exact h u (ht.trans hu) hu'
  have hh := (uniqueDiffWithinAt_Ici t).eq_deriv _ hv.hasDerivWithinAt
      (ha.congr_of_eventuallyEq he (h t ht hc))
  simp only [h t ht hc] at hh
  rw [hh]
  module

end RadialTime

end Horizon

end ThreeBody.Space
