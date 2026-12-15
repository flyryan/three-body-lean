module

public import ThreeBody.SpatialAxisRational

/-! # Which searches succeed for the same rational launch -/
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

namespace Example
open BoundedPair (Tail Opening clearance)

open Enclosures

/-- With an explicit numerator and denominator, one equality test decides
which of the three searches eventually succeeds. -/
theorem searches (q : ℚ) (hq : |q| ≤ 1/2) :
    (∀ᶠ n in atTop, Depart.search (input q) n = true) ∧
    (∀ᶠ n in atTop, Enclosures.Partition.search (input q) n = true) ∧
    ((∃ n, Detect.step (input q) n = true) ↔ q ≠ 0) ∧
    ((∀ᶠ n in atTop, Detect.search (input q) n = true) ↔ q ≠ 0) := by
  have hu : |(q:ℝ)| ≤ 1/2 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hq
    push_cast at h
    exact h
  obtain ⟨D,f,i⟩ := exists_control hu
  have H := (physical_iff q (valid q)).mpr i.launch
  rw [←Depart.finds _ H,←Enclosures.Partition.finds _ H,
    ←Detect.detects _ H,←Detect.finds _ H,Depart.Claim,Depart.Result,
    fromTrio_ok,fromTrio_ok,masses_eq,x_eq,v_eq,i.annulus]
  have h : (q:ℝ) ≠ 0 ↔ q ≠ 0 := by norm_cast
  exact ⟨⟨(budget hu).2.trans (by norm_num),i.outcome.1⟩,i.outcome,h,h⟩

end Example

end Tidal.Isosceles

end ThreeBody.Space
