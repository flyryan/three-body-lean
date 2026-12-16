module

public import ThreeBody.SpatialMassInputsValid

/-! # The same cutoff after any common positive change of mass units -/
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

structure Proportional (M N : Masses) (c : ℝ) : Prop where
  pos : 0<c
  first : M.m₁=c*N.m₁
  second : M.m₂=c*N.m₂
  third : M.m₃=c*N.m₃

lemma Proportional.rotate (j : Proportional M N c) :
    Proportional (masses M) (masses N) c :=
  ⟨j.pos,j.second,j.third,j.first⟩

lemma Proportional.arrange (j : Proportional M N c) :
    Proportional (heaviest M) (heaviest N) c := by
  have hh : (M.m₂≤M.m₁ ∧ M.m₃≤M.m₁) ↔ (N.m₂≤N.m₁ ∧ N.m₃≤N.m₁) := by
    rw [j.first,j.second,j.third,mul_le_mul_iff_right₀ j.pos,mul_le_mul_iff_right₀ j.pos]
  have ht : M.m₃≤M.m₂ ↔ N.m₃≤N.m₂ := by
    rw [j.second,j.third,mul_le_mul_iff_right₀ j.pos]
  unfold heaviest
  simp only [hh,ht]
  split
  · exact j
  split
  · exact j.rotate
  exact j.rotate.rotate

lemma Proportional.factors (j : Proportional M N c) :
    Resolution.curvature M=Resolution.curvature N ∧
      Resolution.offset M=Resolution.offset N := by
  have ha : left M=left N := by
    rw [Flyout.left,Flyout.left,j.second,j.third,←mul_add,mul_div_mul_left _ _ j.pos.ne']
  have hb : right M=right N := by
    rw [Flyout.right,Flyout.right,j.second,j.third,←mul_add,mul_div_mul_left _ _ j.pos.ne']
  constructor
  · rw [Resolution.curvature,Resolution.curvature,Resolution.contrast,Resolution.contrast,ha,hb]
  rw [offset_eq,offset_eq,ratio,ratio,j.first,j.second,j.third,←mul_add,
    mul_div_mul_left _ _ j.pos.ne']

theorem Proportional.equivalent (j : Proportional M N c) (n : ℕ) :
    Suffices M n ↔ Suffices N n := by
  rw [rational_test,rational_test,j.arrange.factors.1,j.arrange.factors.2]

variable {a₀ b₀ c₀ : ℚ}

theorem units (hs : 0<s) (ha : M.m₁=s*a₀) (hb : M.m₂=s*b₀) (hc : M.m₃=s*c₀)
    (n : ℕ) : Suffices M n ↔ order a₀ b₀ c₀ ≤ n := by
  have h₁ : 0<(a₀:ℝ) := pos_of_mul_pos_right (ha ▸ M.h₁ : 0<s*a₀) hs.le
  have h₂ : 0<(b₀:ℝ) := pos_of_mul_pos_right (hb ▸ M.h₂ : 0<s*b₀) hs.le
  have h₃ : 0<(c₀:ℝ) := pos_of_mul_pos_right (hc ▸ M.h₃ : 0<s*c₀) hs.le
  let N : Masses := ⟨a₀,b₀,c₀,1,h₁,h₂,h₃,one_pos⟩
  have j : Proportional M N s := ⟨hs,ha,hb,hc⟩
  exact (j.equivalent n).trans (order_ok rfl rfl rfl n)

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
