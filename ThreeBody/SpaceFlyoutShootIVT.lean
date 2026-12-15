module

public import ThreeBody.SpaceFlyoutShootOpening

/-! # Zero limiting angular momentum at adjustable outer speed -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

/-- The class selected by shooting. The definition still allows
binary collisions. They are excluded separately. -/
structure Chosen (p k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  run : MaximalFlight mass initial (velocity p k) D f
  fast : 1 ≤ p
  small : |k| < 1/100
  limit : Tendsto (BoundedPair.turn f) atTop (𝓝 0)

lemma speed_cont (hc : Continuous speed) :
    Continuous (fun k => velocity (speed k) k) := by
  unfold velocity
  fun_prop

theorem select (hc : Continuous speed) (hp : ∀ k, 1 ≤ speed k) :
    ∃ k D f, Chosen (speed k) k D f := by
  obtain ⟨g⟩ := launch_exists mass ordinary (speed_cont hc)
  have he (u : ℝ) (hu : u ∈ Icc (-(1/100)) (1/100)) :
      ∀ᶠ w in 𝓝 u, g.admissible 2 (9/10) w := by
    have h : |u| < 1/10 := by
      rw [abs_lt]; constructor <;> linarith only [hu.1,hu.2]
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact ⟨pace (speed w),pace_min (hp w),opens (g.maximal w) (hp w) hw⟩
  have hx (k : ℝ) : spin initial (velocity (speed k) k) 2 = k := initial_turn _ _
  obtain ⟨k,hk,hi⟩ := g.aim (by norm_num : (0:ℝ) < 9/10) (by norm_num) flat
    (fun x _ => flat_velocity _ x) he
    (by rw [hx,offset_norm];norm_num [angularCost,mass])
    (by rw [hx,offset_norm];norm_num [angularCost,mass])
  exact ⟨k,_,_,g.maximal k,hp k,abs_lt.mpr hk,hi⟩

namespace Chosen
variable (g : Chosen p k D f)
include g

lemma tail : Tail mass (mass.energyOf initial (velocity p k)) 2 D f 0 (pace p) :=
  opens g.run g.fast (g.small.trans (by norm_num))

def leg : Leg mass f :=
  ⟨_,0,2,pace p,D,g.run.flight,g.tail⟩

lemma future (ht : 0 ≤ t) : t ∈ D := g.tail.future ht

lemma ordinary_at_zero : Sundman.ordinary (f 0) := g.run.position.symm ▸ ordinary

lemma physical (ht : 0 ≤ t) : Physical mass (mass.energyOf initial (velocity p k)) f t :=
  g.run.flight.laws _ (g.future ht)

lemma outcome : Outcome D f := g.tail.outcome

lemma spin_norm (ht : 0 ≤ t) : ‖BoundedPair.turn f t‖ = |signed f t| :=
  turn_norm g.run flat (flat_velocity _ _) (g.future ht)

lemma room (ht : 0 ≤ t) : 498 + pace p * t ≤ clearance mass 2 f t := by
  have h := g.tail.grows t ht
  rw [clearance]
  rw [initial_radius g.run] at h
  linarith only [h]

lemma clear (ht : 0 ≤ t) : 498 ≤ clearance mass 2 f t :=
  le_trans (le_add_of_nonneg_right (mul_nonneg g.tail.pace.le ht)) (g.room ht)

lemma separation (ht : 0 ≤ t) : 498 ≤ Ejection.separation (f t) :=
  (g.clear ht).trans (BoundedPair.below mass (g.tail.short t ht).le)

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
