module

public import ThreeBody.SpatialMassInputsDate

/-! # Two rational invariants suffice even for certain irrational mass ratios -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Prescribed
open Resolution Resolution.Locator

open ThreeBody.Space.RootSigns.Classify (order level level_ok order_ok)

/-- A ratio of total masses q and the squared fractional difference u of
the two lighter bodies suffice. Either lighter body's fraction can be irrational. -/
def shapeOrder (q u : ℚ) : ℕ :=
  level (1+(1-u)/(4*u)) (11/q)

lemma curvature_eq (M : Masses) :
    Resolution.curvature M=1+(1-splitSq M)/(4*splitSq M) := by
  have hs : 1-splitSq M=(left M*right M)*4 := by
    rw [splitSq]
    linear_combination -(1+left M+right M)*Flyout.split M
  rw [hs,Resolution.curvature,Resolution.contrast,splitSq,mul_comm (left M*right M),
    mul_div_mul_left _ _ (by norm_num : (4:ℝ)≠0)]

lemma offset_eq (M : Masses) :
    Resolution.offset M=11/ratio M := by
  have hm := M.h₁
  have ht := add_pos M.h₂ M.h₃
  rw [Resolution.offset,Resolution.weight,ratio,Masses.total]
  field_simp
  ring

theorem with_ratios {c d : ℚ}
    (hc : ratio (heaviest M)=c) (hd : splitSq (heaviest M)=d) (n : ℕ) :
    Suffices M n ↔ shapeOrder c d≤n := by
  apply level_rule
  · rw [curvature_eq,hd]
    push_cast
    rfl
  rw [offset_eq,hc]
  push_cast
  rfl

theorem shape_date {c d : ℚ}
    (hc : ratio (heaviest M)=c) (hd : splitSq (heaviest M)=d) (ht : 0<t) (n : ℕ) :
    ¬Dates.Tie M n t ↔ shapeOrder c d ≤ n :=
  (Dates.first_iff M n ht).symm.trans (with_ratios hc hd n)

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
