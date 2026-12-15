module

public import ThreeBody.SpaceFlyoutCoulombPattern

/-! # A finite snapshot test using only differences, dot and cross products and one mass equality -/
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
open Flyout (left right)
variable {j : ℝ → Triple3} {Z : Triple3}

/-- Twice the vector from the midpoint of BC to A, irrespective of masses. -/
def median (P : Triple3) : E := (P.1-P.2.1)+(P.1-P.2.2)

/-- This condition has no divisions or choices of direction. It classifies contacts
only once the stated bounded-pair escape hypothesis has been established. -/
def RepeatTest (M : Masses) (Q V : Triple3) : Prop :=
  moment (pair Q) (pair V) = 0 ∧
    ((moment (pair Q) (median Q) = 0 ∧ moment (pair Q) (median V) = 0) ∨
      (M.m₂=M.m₃ ∧ ⟪median Q,pair Q⟫ = 0 ∧ ⟪median V,pair Q⟫ = 0))

lemma median_eq (M : Masses) (P : Triple3) :
    median P = (2:ℝ) • Flyout.offset M P + (right M-left M) • pair P := by
  rw [median,Flyout.first M,Flyout.second M]
  module

lemma axial_median (M : Masses) (hp : moment d (pair P) = 0) :
    moment d (median P) = 0 ↔ moment d (Flyout.offset M P) = 0 := by
  rw [median_eq M,moment_add,Average.area_right,Average.area_right,hp,smul_zero,add_zero,
    smul_eq_zero,or_iff_right two_ne_zero]

lemma normal_median (d : E) (P : Triple3) (he : M.m₂ = M.m₃) :
    ⟪median P,d⟫ = 0 ↔ ⟪Flyout.offset M P,d⟫ = 0 := by
  rw [median_eq M,(imbalance M).mpr he,sub_self,zero_smul,add_zero,real_inner_smul_left,
    mul_eq_zero,or_iff_right two_ne_zero]

lemma along_iff :
    RepeatTest M Q V ↔
      (AxialState M (pair Q) Q ∧ AxialState M (pair Q) V) ∨
      (M.m₂=M.m₃ ∧ PlaneState M (pair Q) Q ∧ PlaneState M (pair Q) V) := by
  by_cases hv : moment (pair Q) (pair V) = 0
  · have h₁ := axial_median M (P:=Q) (moment_self (pair Q))
    have h₂ := axial_median M hv
    by_cases he : M.m₂=M.m₃
    · simp only [RepeatTest,AxialState,PlaneState,hv,he,moment_self,h₁,h₂,
        normal_median _ _ he,true_and]
    simp only [RepeatTest,AxialState,PlaneState,hv,he,moment_self,h₁,h₂,
      true_and,false_and,or_false]
  simp [RepeatTest,AxialState,PlaneState,hv]

end Tidal.LongRange

end ThreeBody.Space
