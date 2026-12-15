module

public import ThreeBody.SpaceFlyoutWaveFrame

/-! # The relative equation in the exterior frame -/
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
namespace Law
variable (L : o.Law s)
include L

lemma X_norm : ‖o.X s‖ = o.r s := by
  rw [X,norm_mul,Complex.norm_conj,L.frame_norm,one_mul];rfl

lemma U_norm : ‖o.U s‖ = ‖o.u s‖ := by
  rw [U,norm_mul,Complex.norm_conj,L.frame_norm,one_mul]

lemma j_eq : o.j s = (conj (o.X s)*o.U s).im := by
  rw [X,U,map_mul,starRingEnd_self_apply]
  rw [show o.frame s * conj (o.x s) * (conj (o.frame s)*o.u s) =
    o.frame s * conj (o.frame s) * (conj (o.x s) * o.u s) by ring,L.frame_unit,one_mul];rfl

lemma X_nonzero : o.X s ≠ 0 := norm_pos_iff.mp (L.X_norm.symm ▸ L.hr : 0 < ‖o.X s‖)

lemma flow_X :
    HasDerivAt o.X ((o.r s:ℂ)*o.U s - Complex.I * o.omega s * o.X s) s := by
  convert! L.flow_conj.mul L.rx using 1
  rw [U,X];ring

lemma flow_U :
    HasDerivAt o.U ((o.r s:ℂ)*o.tide s - 2*o.X s/(o.r s:ℂ)^2 -
        Complex.I * o.omega s * o.U s) s := by
  convert! L.flow_conj.mul L.ru using 1
  rw [tide,X,U,pullC,show ‖o.x s‖ = o.r s from rfl]
  have hr := L.r_ne
  field_simp
  ring

lemma flow_h :
    HasDerivAt o.h (o.r s * (conj (o.U s)*o.tide s).re) s := by
  rw [U,tide,map_mul,starRingEnd_self_apply]
  rw [show o.frame s * conj (o.u s) * (conj (o.frame s)*o.F s) =
    o.frame s * conj (o.frame s) * (conj (o.u s) * o.F s) by ring,L.frame_unit,one_mul]
  exact L.rh

lemma X_velocity_cont : ContinuousAt (fun t =>
    (o.r t:ℂ)*o.U t - Complex.I * o.omega t * o.X t) s := by
  have hr : ContinuousAt o.r s := L.rx.continuousAt.norm
  have hh : ContinuousAt o.H s := (Complex.continuous_im.continuousAt.comp
    ((conj_rate L.ry).continuousAt.mul L.rv.continuousAt) : _)
  have hw : ContinuousAt o.omega s := (hr.mul hh).div (L.rR.continuousAt.pow 2)
    (pow_ne_zero _ L.hR.ne')
  exact ((Complex.continuous_ofReal.continuousAt.comp hr).mul L.flow_U.continuousAt).sub
    ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hw)).mul
      L.flow_X.continuousAt)

end Law

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
