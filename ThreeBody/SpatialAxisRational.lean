module

public import ThreeBody.SpatialAxisThreshold
public import ThreeBody.SpaceFlyoutRational
public import ThreeBody.SpaceFlyoutFinder
public import ThreeBody.SpaceFlyoutPartition

/-! # Rational inputs for the collision threshold -/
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

def input (q : ℚ) : Problem :=
  ⟨1,1,1,1,(![24,0,0],![0,-1/2,0],![0,1/2,0]),
    (![1,0,0],![0,0,-q/2],![0,0,q/2])⟩

theorem valid (q : ℚ) : (input q).Valid := by
  change (input 0).Valid
  decide +kernel

lemma masses_eq (q : ℚ) (h : (input q).Valid) : ((input q).system h).physical = system := by
  simp [System.physical,Problem.system,system,input]

lemma x_eq (q : ℚ) : Search.realize (input q).X = points := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [Search.realize,Search.point,points,Ejection.Line.pt,input]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [Search.realize,Search.point,points,Ejection.Line.pt,input]

lemma v_eq (q : ℚ) : Search.realize (input q).V = velocities q := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [Search.realize,Search.point,velocities,Ejection.Line.pt,input]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [Search.realize,Search.point,velocities,Ejection.Line.pt,input]

lemma physical_iff (q : ℚ) (h : (input q).Valid) :
    (input q).Flight h D f ↔ MaximalFlight system points (velocities q) D f := by
  rw [Problem.Flight,masses_eq,x_eq,v_eq]

end Example

end Tidal.Isosceles

end ThreeBody.Space
