module

public import ThreeBody.SpaceFlyoutSlopeCourse

/-! # The signed component captures the full tidal torque away from a small gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

def drive (M : Masses) (P : Triple3) := moment (pair P) (Bounds.field M P)

def skew (M : Masses) (P : Triple3) :=
  (M.G*M.m₁) * ((‖P.2.2-P.1‖^3)⁻¹ - (‖P.2.1-P.1‖^3)⁻¹)

lemma drive_eq (M : Masses) (P : Triple3) :
    drive M P = skew M P • moment (pair P) (Flyout.offset M P) := by
  ext i
  fin_cases i <;>
    simp [drive,skew,Bounds.field,Flyout.offset,pair,moment,pull] <;> ring

lemma nearer (h : ‖pair P‖^2 < ⟪pair P,Flyout.offset M P⟫) :
    ‖P.2.2-P.1‖ < ‖P.2.1-P.1‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  have he : P.2.2-P.1 = pair P + (P.2.1-P.1) := by unfold pair; abel
  have hu : P.2.1-P.1 = -(Flyout.offset M P + right M • pair P) := by
    rw [←Flyout.first];abel
  rw [he,norm_add_sq_real,hu,inner_neg_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith only [h,sq_nonneg ‖pair P‖,mul_nonneg (right_pos M).le (sq_nonneg ‖pair P‖)]

lemma skew_pos (hs : 0 < separation P)
    (hx : ‖pair P‖^2 < ⟪pair P,Flyout.offset M P⟫) : 0 < skew M P := by
  refine mul_pos (mul_pos M.grav M.h₁) (sub_pos.mpr ?_)
  rw [←one_div,←one_div]
  exact one_div_lt_one_div_of_lt (pow_pos (lt_min_iff.mp hs).2 3)
    (pow_lt_pow_left₀ (nearer hx) (norm_nonneg _) (by decide))

namespace Shot

variable {A : Layout M} (g : Shot A p H ξ D f)
include g

lemma drive_rate (ht : 0 ≤ t) :
    HasDerivAt (BoundedPair.turn f) (drive M (f t)) t :=
  BoundedPair.turn_rate g.run.flight (g.future ht) (g.tail.apart ht)

lemma cone (ht : 0 ≤ t) (hr : 0 < lengthAt f t)
    (hi : 20 / A.u * ‖BoundedPair.turn f t‖ ≤ lengthAt f t) :
    0 < drive M (f t) 2 ∧ ‖drive M (f t)‖ ≤ 2 * drive M (f t) 2 := by
  have hx : ‖pair (f t) - lengthAt f t • base‖ ≤ lengthAt f t / 8 := by
    apply (g.towards ht).trans
    rw [div_eq_mul_inv] at hi ⊢
    linarith only [hi,hr]
  have hs := (mul_pos (by norm_num : (0:ℝ) < 500) A.ha).trans_le (g.size ht)
  obtain ⟨hd,he⟩ := oblique hr hs hx (g.direction ht)
  have hp : ‖pair (f t)‖^2 < ⟪pair (f t),Flyout.offset M (f t)⟫ := by
    apply lt_trans _ hd
    change lengthAt f t ^ 2 < _
    have hf : lengthAt f t < 2*A.a := g.tail.short t ht
    have hh : lengthAt f t < 2/5*(A.R+p*t) := by linarith only [A.ha,hf,g.size ht]
    linarith only [mul_lt_mul_of_pos_left hh hr]
  have hv := skew_pos (g.tail.apart ht) hp
  have hu := moment_le (pair (f t)) (jacobi M f t)
  have hl : ‖moment (pair (f t)) (jacobi M f t)‖ ≤ 2 * moment (pair (f t)) (jacobi M f t) 2 := by
    apply hu.trans
    change lengthAt f t * _ ≤ _
    linarith only [he,mul_le_mul_of_nonneg_left (g.norm_cap ht) hr.le,mul_pos hr hs]
  rw [drive_eq,norm_smul_of_nonneg hv.le,PiLp.smul_apply,smul_eq_mul]
  exact ⟨mul_pos hv ((by positivity : 0 < 3/5*lengthAt f t*(A.R+p*t)).trans he),
    (mul_le_mul_of_nonneg_left hl hv.le).trans (by unfold jacobi; apply le_of_eq;ring)⟩

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
