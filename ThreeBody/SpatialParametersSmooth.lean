module

public import ThreeBody.SpatialParametersDomain

/-! # All coefficients are smooth functions in a single open coordinate chart -/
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


namespace Parameters
open MeasurementDimension
open Lift.Sparse
variable {a b : Params} {j : Data}

open MvPolynomial

lemma evaluate (P : Formula.Poly) (f : Params → Formula.Slot → ℝ)
    (hf : ∀ k, ContDiff ℝ 1 (fun x => f x k)) :
    ContDiff ℝ 1 (fun x => aeval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (hf n)

lemma components (i : Fin 11) :
    ContDiff ℝ 1 (fun x : Params => Formula.vector (data x) i) := by
  fin_cases i <;> simp [Formula.vector,data,Matrix.cons_val] <;> fun_prop

/-- The analytic coefficient of any order depends smoothly on all nine
parameters. This uses the polynomial recurrence, without a cutoff on n. -/
theorem reading (n : ℕ) : ContDiff ℝ 1 (fun x => record (data x) n) := by
  let f := fun x => Formula.instanceAt (data x) (data 0)
  have hf (k : Formula.Slot) : ContDiff ℝ 1 (fun x => f x k) := by
    rcases k with ⟨_|_,m⟩
    · exact components m
    exact contDiff_const
  have h := evaluate (Formula.difference n) f hf
  have he : (fun x => aeval (f x) (Formula.difference n)+record (data 0) n)=
      fun x => record (data x) n := by
    ext x
    rw [show f x=Formula.instanceAt (data x) (data 0) by rfl,
      Formula.evaluate,sub_add_cancel]
  rw [←he]
  exact h.add contDiff_const

end Parameters
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
