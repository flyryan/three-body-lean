module

public import ThreeBody.SpatialMagicMoments

/-! # Response of the direction of collision and the fifth angular polynomial -/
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
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

def strength (M : Masses) := M.G*M.m₁/‖point M‖^3

lemma strength_eq (hm : marker M=1) : strength M=1/(1+ratioOf M) := by
  have hp := apart M
  have hq := ratio_pos M
  have he := unit_field hm
  have hi := unit_size M
  rw [Fork.outside,Detection.gravity,←mass_ratio M,div_eq_iff hp.ne',one_mul] at he
  rw [strength,div_eq_div_iff (by positivity) (by positivity),one_mul]
  linear_combination M.G*M.m₁*(1+ratioOf M)*(-hi) + ‖point M‖^2*he

lemma shape_zero (M : Masses) (a : ℝ) :
    shapePower M (point M) (a • point M) ray=0 := by
  have hz : 3*⟪a • point M,ray⟫^2-‖a • point M‖^2=0 := by
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
    linear_combination a^2*triple_sq M
  rw [shapePower,hz,triple_sq,sub_self,mul_zero,sub_zero,mul_zero]

lemma bend_value (M : Masses) :
    bendPower M (point M) ray=coreWeight M*strength M^2*(6/7) := by
  have hp := apart M
  have hz := triple_sq M
  have h : ⟪point M,ray⟫^2=‖point M‖^2/3 := by linarith only [hz]
  have hu : 3*⟪point M,ray⟫*glint M (point M) ray = 6/7*(M.G*M.m₁)/‖point M‖ := by
    rw [glint]
    field_simp
    rw [h]
    ring
  rw [bendPower,hu,A2,coreWeight,strength]
  field_simp

lemma fifth (M : Masses) :
    L5 ⟪point M,ray⟫ (‖point M‖^2)=‖point M‖^5*(√(1/3)/6) := by
  have hz := projection M
  rw [cosine,div_eq_iff (apart M).ne'] at hz
  have h : (√(1/3))^2=1/3 := Real.sq_sqrt (by norm_num)
  rw [L5,hz]
  linear_combination ‖point M‖^5*√(1/3)*(49/8-63/8*(√(1/3))^2)*h

lemma pair_square (M : Masses) : left M^2+right M^2=1-2*share M := by
  have h := Flyout.split M
  rw [share]
  nlinarith only [congrArg (fun z : ℝ => z^2) h]

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
