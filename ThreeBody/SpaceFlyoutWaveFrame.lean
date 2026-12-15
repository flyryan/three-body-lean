module

public import ThreeBody.SpaceFlyoutWavePhysical

/-! # Angular rate and acceleration of the exterior direction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
namespace Orbit
variable {o : Orbit}
def frame (o : Orbit) (s : ℝ) := o.y s / (o.R s:ℂ)
def omega (o : Orbit) (s : ℝ) := o.r s * o.H s / (o.R s)^2
def X (o : Orbit) (s : ℝ) := conj (o.frame s) * o.x s
def U (o : Orbit) (s : ℝ) := conj (o.frame s) * o.u s
def tide (o : Orbit) (s : ℝ) := conj (o.frame s) * o.F s
def radial (o : Orbit) (s : ℝ) := (conj (o.frame s) * o.G s).re

lemma projected_rate (o : Orbit) :
    conj (o.frame s)*o.v s = o.J s + ((o.H s:ℂ)/o.R s)*Complex.I := by
  rw [frame,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div]
  apply Complex.ext <;> simp [J,H,Complex.div_ofReal_re,Complex.div_ofReal_im]

lemma real_mul_im (a : ℝ) (z : ℂ) : ((a:ℂ)*z).im = a*z.im := by simp
lemma real_mul_re (a : ℝ) (z : ℂ) : ((a:ℂ)*z).re = a*z.re := by simp

namespace Law
variable (L : o.Law s)
include L

lemma R_ne : (o.R s:ℂ) ≠ 0 := by exact_mod_cast L.hR.ne'
lemma r_ne : (o.r s:ℂ) ≠ 0 := by exact_mod_cast L.hr.ne'

lemma frame_norm : ‖o.frame s‖ = 1 := by
  rw [frame,norm_div,Complex.norm_of_nonneg L.hR.le]
  exact div_self L.hR.ne'

lemma frame_unit : o.frame s * conj (o.frame s) = 1 := by
  rw [Complex.mul_conj',L.frame_norm];simp

lemma flow_frame :
    HasDerivAt o.frame (Complex.I * o.omega s * o.frame s) s := by
  have he : o.v s = o.frame s*(o.J s+((o.H s:ℂ)/o.R s)*Complex.I) := by
    rw [←projected_rate,←mul_assoc,L.frame_unit,one_mul]
  have hv : o.y s = o.frame s * o.R s := (div_mul_cancel₀ _ L.R_ne).symm
  have hd := L.ry.div L.rR.ofReal_comp L.R_ne
  have hr := L.R_ne
  convert! hd using 1
  rw [he,hv,omega]
  push_cast
  field_simp
  ring

lemma flow_conj :
    HasDerivAt (fun u => conj (o.frame u)) (-Complex.I * o.omega s * conj (o.frame s)) s := by
  simpa only [map_mul,Complex.conj_ofReal,Complex.conj_I] using conj_rate L.flow_frame

lemma flow_J :
    HasDerivAt o.J (o.r s * (o.radial s + o.H s^2/o.R s^3)) s := by
  have eq : o.J = fun t => (conj (o.frame t)*o.v t).re := by
    funext t; rw [projected_rate];simp
  rw [eq]
  have hd := real_rate (L.flow_conj.mul L.rv)
  convert! hd using 1
  rw [show (-Complex.I * (o.omega s:ℂ) * conj (o.frame s)) * o.v s +
      conj (o.frame s) * (o.r s * o.G s) =
      -(Complex.I * ((o.omega s:ℂ) * (conj (o.frame s)*o.v s))) +
      o.r s * (conj (o.frame s) * o.G s) by ring]
  rw [Complex.add_re,Complex.neg_re,Complex.I_mul_re,neg_neg,real_mul_im,
    real_mul_re,projected_rate]
  simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_I_im,
    Complex.div_ofReal_re,Complex.ofReal_re,radial,omega]
  have hR := L.hR
  field_simp
  ring

end Law

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
