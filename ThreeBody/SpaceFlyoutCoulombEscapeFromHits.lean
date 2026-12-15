module

public import ThreeBody.SpaceFlyoutCoulombAtContact

/-! # Unbounded collision dates force escape at any nonnegative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Forward
variable (j : Forward M e D f)

open Detection (rho)
open Ejection (radialSpeed weight)
open BoundedPair (binding binding_pos)


def border (M : Masses) := √(outerMass M) * (4 * Ejection.weight M)

lemma fast_from_surplus (M : Masses) {q R : ℝ} (he : 0 ≤ e) (hr : 0 < R)
    (h : 4*Ejection.weight M < (outerMass M*q^2 - 2*e)*R) :
    4*Detection.gravity M < q^2*R := by
  apply lt_of_mul_lt_mul_left _ (outer_pos M).le
  rw [←BoundedPair.total_weight] at h
  linarith only [h,mul_nonneg he hr.le,binding_pos M]

include j

theorem at_contact (ht : 0 ≤ t) (hz : lengthAt f t = 0)
    (hd : 0 < dilationAt M f t) (hb : border M < score M e f t) :
    BoundedPair.Signal M e f t := by
  have hr := j.impact_far ht hz
  rw [j.impact_score ht hz,border] at hb
  rw [j.impact_speed ht hz] at hd
  have hs := lt_of_mul_lt_mul_left hb (Real.sqrt_nonneg _)
  refine ⟨?_,pos_of_mul_pos_left (pos_of_mul_pos_right hd (outer_pos M).le) hr.le,
    fast_from_surplus M j.energy hr hs,hs⟩
  change 2*lengthAt f t < rho M f t
  rwa [hz,mul_zero]

/-- The repeated contacts themselves imply both confinement of the
contacting pair and linear escape from it. -/
theorem escape (hc : Contacts f) : Outcome D f := by
  have hf := (j.contact_growth hc).eventually (eventually_gt_atTop (border M))
  obtain ⟨t,hz,⟨ht,hd⟩,hb⟩ := (hc.and_eventually
    (((eventually_ge_atTop (0:ℝ)).and j.expanding).and hf)).exists
  exact (j.at_contact ht hz hd hb).outcome j.law (j.here ht)

/-- Even before the identity of the receding body is known, recurrence
by a named pair is equivalent to one integer test and a launch symmetry. -/
theorem criterion (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) :
    Contacts f ↔ RepeatTest M Q V ∧ ∃ n : ℕ, (n:ℝ) ∈ D ∧ BoundedPair.Signal M e f n := by
  rw [←BoundedPair.integer_iff j.law]
  constructor
  · intro hc
    have h := j.escape hc
    exact ⟨(initial H h ho).mp hc,h⟩
  exact fun ⟨hs,h⟩ => (initial H h ho).mpr hs

end Forward

end Tidal.LongRange

end ThreeBody.Space
