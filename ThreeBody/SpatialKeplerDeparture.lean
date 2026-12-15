module

public import ThreeBody.SpatialKeplerDifference
public import ThreeBody.SpaceFlyoutRecognition

/-! # Data on the separating part of a trajectory -/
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

/-- Estimates valid on an entire ray, after any earlier encounters. -/
structure Departure (M : Masses) (f : ℝ → Triple3) where
  bounds : Bounds M
  future : ∃ (D : Set ℝ) (T : ℝ), bounds.Future f D T

lemma from_detection (H : MaximalFlight M Q V D f) (hh : Detection.Hyperbolic M D f) :
    Nonempty (Departure M f) := by
  obtain ⟨n,_,b,hb⟩ := Detection.witness_future H hh
  exact ⟨b,D,n,hb⟩

variable (h : Departure M f)
include h

lemma Departure.late :
    ∀ᶠ t in atTop, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (M.accel (f t)) t := by
  obtain ⟨D,T,H⟩ := h.future
  exact (eventually_ge_atTop T).mono H.motion

lemma Departure.bound_energy :
    ∀ᶠ t in atTop, specific M (f t) (deriv f t) ≤ -(gm M/h.bounds.L) := by
  obtain ⟨D,T,H⟩ := h.future
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (le_add_of_nonneg_right (h.bounds.cost_nonneg h.bounds.work_pos.le _)).trans
    (H.energy t ht).le

lemma Departure.rotation :
    ∀ᶠ t in atTop, h.bounds.j ≤ ‖spin (f t) (deriv f t)‖ := by
  obtain ⟨D,T,H⟩ := h.future
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (le_add_of_nonneg_right (h.bounds.cost_nonneg h.bounds.torque_pos.le _)).trans
    (H.angular t ht)

lemma Departure.recedes :
    ∀ᶠ t in atTop, h.bounds.v/2*t ≤ h.bounds.gap (f t) := by
  obtain ⟨D,T,H⟩ := h.future
  have hm : Tendsto (fun t : ℝ => h.bounds.v/2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (div_pos h.bounds.pace (by norm_num))
  filter_upwards [eventually_ge_atTop T,hm.eventually
    (eventually_ge_atTop (h.bounds.w*h.bounds.L+h.bounds.v*T))] with t ht ha
  rw [Bounds.gap]
  linarith only [ha,H.distance t ht,norm_nonneg (Flyout.offset M (f T))]

lemma Departure.zone : ∀ᶠ t in atTop, h.bounds.Zone (f t) := by
  obtain ⟨D,T,H⟩ := h.future
  filter_upwards [h.recedes,eventually_gt_atTop 0,eventually_ge_atTop T] with t ht hp ha
  obtain ⟨hl,hr⟩ := H.pair_bounds t ha
  exact ⟨(mul_pos (div_pos h.bounds.pace (by norm_num)) hp).trans_le ht,hr.le,hl.le⟩

lemma Departure.radial : ∀ᶠ t in atTop, h.bounds.minimum ≤ ‖pair (f t)‖ :=
  h.zone.mono fun _ h => h.big

lemma Departure.positions : Decay 0 (fun t => pair (f t)) :=
  limited (b:=h.bounds.L) (h.zone.mono fun _ h => h.small)

lemma Departure.velocities : Decay 0 (fun t => pair (deriv f t)) := by
  apply limited (b:=h.bounds.cap/h.bounds.minimum)
  filter_upwards [h.radial,h.bound_energy] with t ht he
  rw [le_div_iff₀ h.bounds.lower,mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (Bounds.confine he).2.2

end Tidal.Scattering

end ThreeBody.Space
