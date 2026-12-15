module

public import ThreeBody.SpatialAverageShares

/-! # An exact factorization and uniform seventh-power bounds -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (Layout Shot total)
open BoundedPair (binding binding_pos)
open Shooting.Tilt (axis axis_norm)
variable {A : Layout M} {H W d : E} {j l θ p : ℝ} {ξ : ℂ}
open Shooting.Inclined (volume pole)
open Shooting (planar)

/-- Mass and gravity factor in the seventh-power estimate. -/
def massFactor (M : Masses) :=
  (M.G*M.m₁)^2/gm M * (outerMass M/binding M)^3

lemma massFactor_pos (M : Masses) : 0 < massFactor M :=
  mul_pos (div_pos (sq_pos_of_pos (mul_pos M.grav M.h₁)) (gm_pos M))
    (pow_pos (div_pos (outer_pos M) (binding_pos M)) _)

def weight (x y z : ℝ) := (225/32*z^2)/(x^4*y^3)

theorem factorization (M : Masses) (ha : 0 < a) (hl : 0 < l) (hw : 0 < ‖W‖) (d : E) :
    depth M (gm M/l^2) W d = massFactor M * a^7 *
      weight (innerShare M a l) (outerShare M a W) (shapeShare W d) := by
  rw [depth,coefficient,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_comm d W,weight,innerShare,outerShare,shapeShare,massFactor,
    Shooting.Inclined.binding_eq]
  have hi := inner_pos M
  have ho := outer_pos M
  have hg := gm_pos M
  field_simp
  ring

lemma weight_bounds {x y z : ℝ} (hx : 9/5 ≤ x ∧ x ≤ 11/5)
    (hy : 13/10 ≤ y ∧ y ≤ 27/10) (hz : 1/5 ≤ z ∧ z ≤ 1/2) :
    1/2000 ≤ weight x y z ∧ weight x y z ≤ 1/12 := by
  have hp : 0 < x := (by norm_num : (0:ℝ) < 9/5).trans_le hx.1
  have hq : 0 < y := (by norm_num : (0:ℝ) < 13/10).trans_le hy.1
  have hr : 0 < z := (by norm_num : (0:ℝ) < 1/5).trans_le hz.1
  constructor
  · refine le_trans (b:=weight (11/5) (27/10) (1/5)) (by norm_num [weight]) ?_
    unfold weight
    gcongr <;> first | exact hx.2 | exact hy.2 | exact hz.1
  refine le_trans (b:=weight (9/5) (13/10) (1/2)) ?_ (by norm_num [weight])
  unfold weight
  gcongr <;> first | exact hx.1 | exact hy.1 | exact hz.2

lemma bounds (g : Shot A p H ξ D f)
    (he : M.energyOf A.points (A.launch p H ξ) = e)
    (hs : |e| ≤ A.budget/4) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hl : 0 < l) (hw : 0 < ‖W‖) (hd : ‖d‖ = 1)
    (hb : innerMass M*l^2 = outerMass M*‖W‖^2 - 2*e)
    (ht : 2/5*p < ⟪d,W⟫) (hc : 3/5*p < moment d W 2) :
    massFactor M * A.a^7 / 2000 ≤ depth M (gm M/l^2) W d ∧
      depth M (gm M/l^2) W d ≤ massFactor M * A.a^7 / 12 := by
  obtain ⟨hx,hy⟩ := shares g he hs hW hb
  obtain ⟨hr,hu⟩ := weight_bounds hx hy (angular_share g hW hd ht hc)
  have hn := mul_pos (massFactor_pos M) (pow_pos A.ha 7)
  rw [factorization M A.ha hl hw]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hr hn.le,
    mul_le_mul_of_nonneg_left hu hn.le]

end Tidal.Average

end ThreeBody.Space
