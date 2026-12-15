module

public import ThreeBody.SpatialKeplerCenter

/-! # Cancellation of the work done on the pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Flyout
variable {m : Bounds M}

def potential (M : Masses) (P : Triple3) :=
  remValue M P (-right M) / right M + remValue M P (left M) / left M

def recoil (M : Masses) (P : Triple3) :=
  (right M)⁻¹ • remForce M P (-right M) + (left M)⁻¹ • remForce M P (left M)

def corrected (M : Masses) (P Z : Triple3) :=
  specific M P Z - (M.G*M.m₁)*potential M P

lemma value_rate (h : m.Zone (f t)) (ha : |a| ≤ m.w) (hf : HasDerivAt f Z t) :
    HasDerivAt (fun t => remValue M (f t) a)
      (⟪Flyout.offset M Z,remForce M (f t) a⟫ -
       a*⟪pair Z,pull (arc M (f t) a)-pull (center M (f t))⟫) t := by
  have hh : HasDerivAt (fun t => center M (f t)) (-Flyout.offset M Z) t :=
    (offset_deriv M hf).neg
  have hp : 0 < ‖center M (f t)‖ := by rw [center,norm_neg]; exact h.radius
  have hd := defect_rate hh ((pair_deriv hf).const_smul a) hp (h.outer.trans_le (arc_lower h ha))
  rw [inner_neg_left,neg_neg,real_inner_smul_left] at hd
  exact hd

lemma potential_rate (h : m.Zone (f t)) (hf : HasDerivAt f Z t) :
    HasDerivAt (fun t => potential M (f t))
      (⟪Flyout.offset M Z,recoil M (f t)⟫ +
       ⟪pair Z,pull ((f t).2.1-(f t).1) - pull ((f t).2.2-(f t).1)⟫) t := by
  have hl := left_pos M
  have hr := right_pos M
  convert! ((value_rate h (mass_left m) hf).div_const (right M)).add
    ((value_rate h (mass_right m) hf).div_const (left M)) using 1
  rw [arc_left,arc_right,recoil,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp only [inner_sub_right]
  field_simp
  ring

lemma corrected_rate (h : m.Zone (f t)) (hf : HasDerivAt f (deriv f t) t)
    (hd : HasDerivAt (deriv f) (M.accel (f t)) t) :
    HasDerivAt (fun s => corrected M (f s) (deriv f s))
      (-(M.G*M.m₁)*⟪Flyout.offset M (deriv f t),recoil M (f t)⟫) t := by
  convert! (Bounds.energy_rate h hf hd).sub ((potential_rate h hf).const_mul (M.G*M.m₁))
    using 1
  rw [Bounds.field,real_inner_smul_right]
  ring

end Tidal.Scattering

end ThreeBody.Space
