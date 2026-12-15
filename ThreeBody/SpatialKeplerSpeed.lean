module

public import ThreeBody.SpatialKeplerDeparture

/-! # The tidal force and the limiting outer velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Flyout

variable (h : Departure M f)
include h

lemma Departure.scaled {X : Type} [NormedAddCommGroup X] {F : ℝ → X} (hc : 0 ≤ c)
    (he : ∀ᶠ t in atTop, ‖F t‖ ≤ c/h.bounds.gap (f t)^n) : Decay n F := by
  exact Decay.linear (h.recedes.and he) (div_pos h.bounds.pace (by norm_num)) hc

lemma Departure.tide : Decay 3 (fun t => Bounds.field M (f t)) := by
  have hm := mul_pos M.grav M.h₁
  have hl := h.bounds.length
  apply h.scaled (c:=2*(M.G*M.m₁)*h.bounds.L) (by positivity)
  filter_upwards [h.zone] with t ht
  exact ht.tide.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.small (by positivity)) (pow_nonneg ht.outer.le 3))

lemma Departure.acceleration : Decay 2 (fun t => Flyout.offset M (M.accel (f t))) :=
  h.scaled (mul_pos M.grav M.total_pos).le (h.zone.mono fun _ ht => ht.force)

lemma Departure.escape_velocity :
    ∃ U : E, h.bounds.v ≤ ‖U‖ ∧
      Tracks 1 (fun t => Flyout.offset M (deriv f t)) (fun _ => U) := by
  obtain ⟨U,hu,hv⟩ := integrate (n:=1) (by decide)
    (F:=fun t => Flyout.offset M (deriv f t))
    (h.late.mono (fun _ ht => offset_deriv M ht.2)) h.acceleration
  refine ⟨U,ge_of_tendsto hu.norm ?_,hv⟩
  obtain ⟨D,T,H⟩ := h.future
  filter_upwards [eventually_ge_atTop T,h.zone] with t ht hz
  apply (H.speed_bound t ht).le.trans
  rw [Flyout.speed,Early.outward,div_le_iff₀ hz.radius,mul_comm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

lemma Departure.outer_velocities : Decay 0 (fun t => Flyout.offset M (deriv f t)) := by
  obtain ⟨_,_,hv⟩ := h.escape_velocity
  exact Decay.tendsto_bound (hv.limit (by decide))

end Tidal.Scattering

end ThreeBody.Space
