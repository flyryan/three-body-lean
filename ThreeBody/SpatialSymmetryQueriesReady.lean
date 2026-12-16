module

public import ThreeBody.SpatialSymmetryQueriesContinuity

/-! # One target for the first answer, independent of any second order -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

lemma ready (n : ℕ) : ∀ᶠ x in 𝓝[>] (0:ℝ), Ready x n := by
  by_cases ho : n%2=1
  · filter_upwards with x a b _ h
    exact ⟨1,one_pos,by rw [h ho,mul_zero,target,ite_eq_right (by omega),ite_eq_left (Or.inl ho)]⟩
  by_cases he : n=0
  · subst n
    filter_upwards with x a b h _
    exact ⟨x⁻¹,inv_pos.mpr h.pos,by
      rw [h.valid.low (by decide)]
      exact inv_mul_cancel₀ h.pos.ne'⟩
  by_cases ht : n=2
  · subst n
    filter_upwards with x a b h _
    exact ⟨1,one_pos,by rw [h.valid.low (by decide),one_mul];rfl⟩
  exact sign (by omega) (by omega)

variable {x₀ : ℝ}

lemma center (hx : 0<x₀) (hs : x₀≤1) : Near x₀ 0 0 :=
  ⟨hx,hs,by rw [abs_zero];positivity,by rw [abs_zero];positivity⟩

/-- Travel between reflected endpoints without crossing the center. -/
lemma along (hx : 0<x₀) (hs : x₀≤1) (ha : a ∈ Icc (-(x₀/4)) (x₀/4)) :
    Near x₀ a (x₀/4-|a|) ∧ ¬(a=0 ∧ x₀/4-|a|=0) := by
  have h := abs_le.mpr ha
  refine ⟨⟨hx,hs,h,?_⟩,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_self _ (abs_nonneg _)
  rintro ⟨rfl,he⟩
  rw [abs_zero,sub_zero] at he
  linarith

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
