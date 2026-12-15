module

public import ThreeBody.SpatialKeplerCorrection

/-! # Convergence of the binary energy at inverse cubic order -/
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

lemma Departure.value (ha : |a| ≤ h.bounds.w) :
    Decay 3 (fun t => remValue M (f t) a) :=
  h.scaled (sq_nonneg _) (h.zone.mono fun _ ht => remValue_bound ht ha)

lemma Departure.force (ha : |a| ≤ h.bounds.w) :
    Decay 4 (fun t => remForce M (f t) a) :=
  h.scaled (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (sq_nonneg _))
    (h.zone.mono fun _ ht => remForce_bound ht ha)

lemma Departure.small_potential : Decay 3 (fun t => potential M (f t)) :=
  ((h.value (mass_left _)).div_const _).add ((h.value (mass_right _)).div_const _)

lemma Departure.small_recoil : Decay 4 (fun t => recoil M (f t)) :=
  ((h.force (mass_left _)).const_smul _).add ((h.force (mass_right _)).const_smul _)

/-- Differentiating the full corrected energy gains an extra inverse
power of time over directly bounding the work of the tidal force. -/
theorem Departure.energy :
    ∃ e : ℝ, e ≤ -(gm M/h.bounds.L) ∧
      Tracks 3 (fun t => specific M (f t) (deriv f t)) (fun _ => e) := by
  have he : Tracks 3 (fun t => specific M (f t) (deriv f t))
      (fun t => corrected M (f t) (deriv f t)) :=
    (h.small_potential.const_mul (M.G*M.m₁)).eq
      (Eventually.of_forall fun _ => by unfold corrected; ring)
  obtain ⟨e,_,ha⟩ := integrate (n:=3) (by decide)
    (F:=fun t => corrected M (f t) (deriv f t))
    (G:=fun t => -(M.G*M.m₁)*⟪Flyout.offset M (deriv f t),recoil M (f t)⟫)
    (by filter_upwards [h.zone,h.late] with t ht hd; exact corrected_rate ht hd.1 hd.2)
    ((h.outer_velocities.inner h.small_recoil).const_mul _)
  have hk := he.trans ha
  exact ⟨e,le_of_tendsto (hk.limit (by decide)) h.bound_energy,hk⟩

end Tidal.Scattering

end ThreeBody.Space
