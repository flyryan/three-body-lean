module

public import ThreeBody.SpatialWeighedSmooth

/-! # At fixed masses every coefficient is smooth in the independent variables -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

variable {x₀ y₀ : u₀.Point}
open MvPolynomial

lemma components (hx : x₀∈u₀.region M) (k : Fin 11) :
    ContDiffAt ℝ 1 (fun x => Formula.vector (u₀.datum M ℓ x) k) x₀ := by
  have h₁ := (smooth_read u₀ 1).contDiffAt (x:=x₀)
  have h₂ := (smooth_read u₀ 2).contDiffAt (x:=x₀)
  have h₃ : ContDiffAt ℝ 1 (fun x => ℓ/u₀.readX x 0) x₀ :=
    contDiffAt_const.div (smooth_read u₀ 0).contDiffAt hx.1.ne'
  have h₀ := (smooth_read u₀ 0).contDiffAt (x:=x₀)
  fin_cases k <;> simp only [Formula.vector,datum,Matrix.cons_val,Fin.reduceFinMk]
  · exact (smooth_size u₀ M).contDiffAt
  · exact contDiffAt_const
  · exact h₂
  · exact h₁
  · exact (h₁.mul h₂).add (smooth_lateral u₀).contDiffAt
  · exact (h₁.pow 2).add (smooth_speed hx.1)
  · exact smooth_shape hx
  · exact contDiffAt_const.div (h₀.pow 3) (pow_ne_zero _ hx.1.ne')
  · exact contDiffAt_const.div (h₀.pow 3) (pow_ne_zero _ hx.1.ne')
  · exact contDiffAt_const.mul h₃
  exact contDiffAt_const.mul (h₃.pow 2)

lemma evaluate (P : Formula.Poly) (f : u₀.Point → Formula.Slot → ℝ)
    (hf : ∀ k, ContDiffAt ℝ 1 (fun x => f x k) x₀) :
    ContDiffAt ℝ 1 (fun x => aeval (f x) P) x₀ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact contDiffAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (hf n)

theorem reading (hx : x₀∈u₀.region M) (n : ℕ) :
    ContDiffAt ℝ 1 (fun x => record (u₀.datum M ℓ x) n) x₀ := by
  let f := fun x => Formula.instanceAt (u₀.datum M ℓ x) (u₀.datum M ℓ 0)
  have hf (k : Formula.Slot) : ContDiffAt ℝ 1 (fun x => f x k) x₀ := by
    rcases k with ⟨_|_,m⟩
    · exact components hx m
    exact contDiffAt_const
  have h := evaluate (Formula.difference n) f hf
  have he : (fun x => aeval (f x) (Formula.difference n)+record (u₀.datum M ℓ 0) n)=
      fun x => record (u₀.datum M ℓ x) n := by
    ext x
    rw [show f x=Formula.instanceAt (u₀.datum M ℓ x) (u₀.datum M ℓ 0) by rfl,
      Formula.evaluate,sub_add_cancel]
  rw [←he]
  exact h.add contDiffAt_const

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
