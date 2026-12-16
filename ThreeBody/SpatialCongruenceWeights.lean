module

public import ThreeBody.SpatialCongruenceScale

/-! # Mass, size, energy and force under simultaneous scaling -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

variable {s : ℝ} {N L : Masses}

namespace Scale

lemma triple (P : Triple3) (s : ℝ) :
    s • P = (s • P.1,s • P.2.1,s • P.2.2) := rfl

lemma mul_spread {d a b : ℝ} (hs : 0 < s) (v : E) :
    (a/s^2)*(b/s^2)/(d/s^2)*⟪s • v,s • v⟫ = a*b/d*⟪v,v⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

lemma mul_binding {G a b : ℝ} (hs : 0 < s) (v : E) :
    (s^5*G)*(a/s^2)*(b/s^2)/‖s • v‖ = G*a*b/‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

lemma force {G a : ℝ} (hs : 0 < s) (v : E) :
    (s^5*G) • ((a/s^2) • pull (s • v)) = s • (G • (a • pull v)) := by
  simp only [pull,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow,mul_inv_rev,smul_smul]
  congr 1
  field_simp

variable (h : Scale s M N)
include h

theorem spread (P : Triple3) : N.spread (s • P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,triple,h.one,h.two,h.three,h.total,←smul_sub,
    mul_spread h.pos]

theorem binding (P : Triple3) : N.binding (s • P) = M.binding P := by
  simp only [Masses.binding,triple,h.one,h.two,h.three,h.grav,←smul_sub,mul_binding h.pos]

theorem energy (P V : Triple3) : N.energyOf (s • P) (s • V) = M.energyOf P V := by
  rw [Masses.energyOf,h.spread,h.binding,Masses.energyOf]

theorem center (P : Triple3) : N.center (s • P) = s • M.center P := by
  have hs := h.pos
  simp only [Masses.center,triple,h.one,h.two,h.three,h.total,smul_add,
    smul_smul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) <;> congr 1 <;> field_simp
  congr 1
  field_simp

theorem acceleration (P : Triple3) : N.accel (s • P) = s • M.accel P := by
  simp only [Masses.accel,triple,h.one,h.two,h.three,h.grav,←smul_sub]
  simp only [smul_add,smul_sub,smul_neg]
  simp only [←smul_sub,force h.pos]

end Scale

end ThreeBody.Space.Congruence
