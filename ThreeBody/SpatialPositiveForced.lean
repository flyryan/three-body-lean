module

public import ThreeBody.SpatialPositiveExcess

/-! # An initial force test that guarantees strictly more time -/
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

def firstTime (M : Masses) (X V : Triple3) :=
  initialTime (M.energyOf X V) (M.spread X) (-M.relative X V)

lemma first_pos (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0)
    (hb : 2*M.energyOf X V₀*M.spread X < (M.relative X V₀)^2) :
    0 < firstTime M X V₀ := by
  have hi := Sundman.size_pos M hx
  have hp := neg_pos.mpr hd
  rw [← neg_sq] at hb
  exact lt_of_lt_of_le (by positivity) (initial_lower_bound he hi hp hb)

lemma forced_accel (H : Run M e z) (he : 0 ≤ e) (hc : Clear z 0)
    (hs : ∀ S ∈ lifetime M e z, S ≤ initialTime e (inertia M (z 0)) (-radial (z 0))) :
    M.accel (pos M (z 0)) =
      ((e-M.spread (vel M (z 0))/2)/inertia M (z 0)) • pos M (z 0) := by
  have h := fixed_acceleration H le_rfl hc
    (fun _ hu hu' => velocity_fit H hu' (forced_excess H he hc hs hu hu'))
  rw [RadialTime.factor,RadialTime.rate,central_coefficient (inertia_pos H 0)
      (forced_excess H he hc hs le_rfl hc),mul_smul] at h
  exact (smul_right_injective _ ((tick_pos _ _ _).mpr hc).ne') h

/-- At nonnegative energy an endpoint no later than the radial
deadline forces *both* initial vector identities. -/
theorem forced (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (H : MaximalFlight M X V₀ D f) (hs : ∀ S ∈ D, S ≤ firstTime M X V₀) :
    Aligned M X V₀ := by
  obtain ⟨z,hz⟩ := start M X V₀ hx
  unfold firstTime at hs
  rw [(H.unique (hz.maximal hx)).1,← inertia_start hz,← radial_start hz] at hs
  have hv := velocity_fit hz.motion hz.regular
    (forced_excess hz.motion he hz.regular hs le_rfl hz.regular)
  have ha := forced_accel hz.motion he hz.regular hs
  rw [radial_start hz,inertia_start hz,hz.positions,hz.velocities] at hv
  rw [inertia_start hz,hz.positions,hz.velocities,centered_spread,Masses.energyOf,
      sub_right_comm,sub_self,zero_sub] at ha
  exact ⟨hv,ha⟩

theorem strictly_past (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (H : MaximalFlight M X V₀ D f) (hn : ¬ Aligned M X V₀) :
    ∃ S ∈ D, firstTime M X V₀ < S := by
  by_contra! hs
  exact hn (forced hx he H hs)

end PositiveTime

end Horizon

end ThreeBody.Space
