module

public import ThreeBody.SpatialRadialRigidity

/-! # An initial force and velocity test for strict survival -/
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

lemma central_coefficient (hi : 0 < I) (hr : excess I r K = 0) (b e : ℝ) :
    (r/I)^2 * b + ((K/2+e)*b*I - r*(2*r*b))/I^2 =
      b*((e-K/2)/I) := by
  rw [excess,speed,div_pow,Real.sq_sqrt hi.le,sub_eq_zero] at hr
  rw [hr]
  field_simp
  ring

theorem central_sample (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (hs : ∀ S ∈ lifetime M e z, S ≤ duration ell (inertia M (z 0)) (radial (z 0)))
    (ht : 0 ≤ t) (hc : Clear z t) :
    M.accel (pos M (z t)) =
      ((e-M.spread (vel M (z t))/2)/inertia M (z t)) • pos M (z t) := by
  have h := fixed_acceleration H ht hc
    (fun _ hu hu' => velocity_fit H hu' (no_excess H hl he hs hu hu'))
  rw [factor,rate,central_coefficient (inertia_pos H t)
      (no_excess H hl he hs ht hc),mul_smul] at h
  exact (smul_right_injective _ ((tick_pos _ _ _).mpr hc).ne') h

/-- A direct condition on the initial positions, forces, and velocities.
Both the velocity and acceleration are tested relative to the moving center. -/
def Aligned (M : Masses) (X V : Triple3) : Prop :=
  centered M V = (M.relative X V / M.spread X) • centered M X ∧
  M.accel (centered M X) = (-(M.binding X)/M.spread X) • centered M X

def instant (M : Masses) (X V : Triple3) :=
  duration (√(-2 * M.energyOf X V)) (M.spread X) (M.relative X V)

lemma instant_pos (hx : Sundman.ordinary X) (he : M.energyOf X V < 0) :
    0 < instant M X V :=
  duration_pos (Real.sqrt_pos.mpr (by linarith only [he])) (Sundman.size_pos M hx) _

/-- Equality in the earliest possible collapse time forces a central configuration
and a pure contraction or expansion, including a release from rest. -/
theorem necessary (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) (hs : ∀ S ∈ D, S ≤ instant M X V) :
    Aligned M X V := by
  obtain ⟨z,hz⟩ := start M X V hx
  have hp : 0 < -2*M.energyOf X V := by linarith only [he]
  have hl := Real.sqrt_pos.mpr hp
  have hu := Real.sq_sqrt hp.le
  unfold instant at hs
  rw [(H.unique (hz.maximal hx)).1,← inertia_start hz,← radial_start hz] at hs
  have hv := velocity_fit hz.motion hz.regular (no_excess hz.motion hl hu hs le_rfl hz.regular)
  have ha := central_sample hz.motion hl hu hs le_rfl hz.regular
  rw [radial_start hz,inertia_start hz,hz.positions,hz.velocities] at hv
  rw [inertia_start hz,hz.positions,hz.velocities,centered_spread,Masses.energyOf,
      sub_right_comm,sub_self,zero_sub] at ha
  exact ⟨hv,ha⟩

theorem strict (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) (hn : ¬ Aligned M X V) :
    ∃ S ∈ D, instant M X V < S := by
  by_contra! hs
  exact hn (necessary hx he H hs)

end RadialTime

end Horizon

end ThreeBody.Space
