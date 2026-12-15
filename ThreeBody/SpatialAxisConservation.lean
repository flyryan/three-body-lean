module

public import ThreeBody.SpatialAxisSymmetry
public import ThreeBody.SpaceFlyoutReserveOrVisits

/-! # An exactly conserved pair spin through every contact -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (innerMass outerMass inner_pos outer_pos)
open Detection (innerRadius outerRadius rho positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)
open Ejection.Line (pt flip)
open BoundedPair (lengthAt curve)

lemma far (hm : Symmetric P) (h : 0 < M.spread P) : 0 < separation P := by
  rw [separation,equal_distances hm,min_self]
  by_contra! hn
  have hb := (equal_distances hm).trans (le_antisymm hn (norm_nonneg _))
  have hb' := sub_eq_zero.mp (norm_eq_zero.mp hb)
  have hc' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  simp [Masses.spread,Masses.relative,hb',hc'] at h

lemma no_torque (hm : Symmetric P) (M : Masses) :
    moment (pair P) (Bounds.field M P) = 0 := by
  rw [equal_force hm]
  ext i
  fin_cases i <;> simp [moment] <;> ring

/-- Symmetry after swapping B and C is enough. In particular, the pair
need not stay in one fixed plane with the third body. -/
theorem turn_constant (H : MaximalFlight M Q V D f) (hm : M.m₂ = M.m₃)
    (hq : Symmetric Q) (hv : Symmetric V) (ht : t ∈ D) : BoundedPair.turn f t = spin Q V := by
  have hr (s : ℝ) (hs : s ∈ D) : HasDerivAt (BoundedPair.turn f) (0:E) s := by
    have h := symmetric_flight H hm hq hv hs
    have hh := BoundedPair.turn_rate H.flight hs (far h (H.flight.laws _ hs).apart)
    rwa [no_torque h] at hh
  have hD : Convex ℝ D := convex_iff_ordConnected.mpr H.flight.interval.ordConnected
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=BoundedPair.turn f) (f':=fun _ => (0:E)) (fun s hs => (hr s hs).hasDerivWithinAt)
    (C:=0) (fun _ _ => (norm_zero : ‖(0:E)‖ = 0).le) hD H.flight.origin ht
  rw [zero_mul] at hh
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  rw [he,BoundedPair.turn,H.position,H.velocity.deriv]

/-- Nonzero initial pair spin rules out every binary contact in the
maximal motion, in either time direction. -/
theorem regular (H : MaximalFlight M Q V D f) (hm : M.m₂ = M.m₃)
    (hq : Symmetric Q) (hv : Symmetric V) (hj : spin Q V ≠ 0) (ht : t ∈ D) :
    Sundman.ordinary (f t) := by
  apply Ejection.outside_regular (far (symmetric_flight H hm hq hv ht) (H.flight.laws _ ht).apart)
  have h : 0 ≤ innerRadius (f t) := norm_nonneg _
  exact h.lt_of_ne fun hz => hj ((turn_constant H hm hq hv ht).symm.trans
    (BoundedPair.turn_zero hz.symm))

end Tidal.Isosceles

end ThreeBody.Space
