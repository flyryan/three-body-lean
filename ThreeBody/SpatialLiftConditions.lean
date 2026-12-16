module

public import ThreeBody.SpatialSweepTest
public import ThreeBody.SpaceFlyoutCoulombImpactRowMap

/-! # When can eleven scalar readings be physical collision data? -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift

/-- Intrinsic tests on the eleven numbers of a collision. The last
three conditions express that two directions and a velocity can
be placed in ordinary Euclidean three-space. -/
structure Possible (i : Data) : Prop where
  size : 0 < i.I
  cusp : 0 < i.Λ
  single : 0 < i.h
  apart : i.h < i.g
  balance : i.I*i.g*i.r=i.Λ*i.h
  gravity : 4*(i.w^2+4*i.r)^3=81*(i.g-i.h)^2
  cosine : i.z^2 ≤ 1
  speed : i.p^2 ≤ i.V
  gram : (i.y-i.p*i.z)^2 ≤ (1-i.z^2)*(i.V-i.p^2)

/-- Centered total energy at these data. -/
def energy (i : Data) : ℝ := 5*i.Λ*i.a/9+i.I*i.V/2-i.I*i.g

/-- Squared angular momentum. -/
def spin (i : Data) : ℝ := i.I^2*(i.V-i.p^2)

variable {i : Data}

lemma Possible.mix (hi : Possible i) : 0 < i.r := by
  have hh : 0 < i.I*i.g*i.r := hi.balance.symm ▸ mul_pos hi.cusp hi.single
  exact pos_of_mul_pos_right hh (mul_pos hi.size (hi.single.trans hi.apart)).le

/-- Mass fractions and the ratio of the pair length scale to the
distance of the spectator. No ordering of the inner bodies is required. -/
theorem Possible.split (hi : Possible i) :
    ∃ b c k : ℝ, 0<b ∧ 0<c ∧ 0<k ∧ b+c=1 ∧ k^3=9*(i.g-i.h)/2 ∧
      (b-c)*k=i.w ∧ b*c*k^2=i.r := by
  let k := √(i.w^2+4*i.r)
  have hr := hi.mix
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have h₂ : k^2=i.w^2+4*i.r := Real.sq_sqrt (by positivity)
  have h₃ : k^3=9*(i.g-i.h)/2 := by
    apply (sq_eq_sq₀ (pow_pos hk _).le
      (by have := sub_pos.mpr hi.apart; positivity)).mp
    rw [show (k^3)^2=(k^2)^3 by ring,h₂]
    linear_combination hi.gravity/4
  have hp : 0 < k+i.w := by nlinarith [sq_nonneg (k+i.w),sq_nonneg (k-i.w)]
  have hn : 0 < k-i.w := by nlinarith [sq_nonneg (k+i.w),sq_nonneg (k-i.w)]
  refine ⟨(k+i.w)/(2*k),(k-i.w)/(2*k),k,by positivity,by positivity,hk,?_,h₃,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  field_simp
  linear_combination h₂

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
