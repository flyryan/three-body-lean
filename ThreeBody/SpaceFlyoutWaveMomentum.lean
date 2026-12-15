module

public import ThreeBody.SpaceFlyoutWaveQuadratic

/-! # Work and torque in the exterior frame -/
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
lemma torque (L : o.Law s) :
    HasDerivAt o.j (o.r s * (conj (o.X s)*o.tide s).im) s := by
  have hj := imag_rate ((conj_rate L.rx).mul L.ru)
  convert! hj using 1
  rw [X,tide,map_mul,starRingEnd_self_apply]
  rw [show o.frame s * conj (o.x s) * (conj (o.frame s)*o.F s) =
    o.frame s * conj (o.frame s) * (conj (o.x s) * o.F s) by ring,L.frame_unit,one_mul]
  rw [map_mul,Complex.conj_ofReal,pullC,
    show (o.r s:ℂ) * conj (o.u s)*o.u s +
      conj (o.x s)*(o.r s*(o.F s-2*(o.x s/(‖o.x s‖:ℂ)^3))) =
      o.r s * (conj (o.x s)*o.F s) + o.r s*(conj (o.u s)*o.u s) -
      2*(o.r s:ℂ)*(conj (o.x s)*o.x s)/(‖o.x s‖:ℂ)^3 by ring,
    Complex.conj_mul',Complex.conj_mul',Complex.sub_im,Complex.add_im,real_mul_im]
  simp [← Complex.ofReal_pow,Complex.div_ofReal_im]

def scale (o : Orbit) (s : ℝ) : ℝ := (√(-o.h s/2))⁻¹

lemma scale_pos (hn : o.h s < 0) : 0 < o.scale s := by
  exact inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith))

lemma scale_sq (hn : o.h s < 0) : o.scale s^2 * (o.h s/2) = -1 := by
  rw [scale,inv_pow,Real.sq_sqrt (by linarith)]
  field_simp [hn.ne]

lemma scale_rate (L : o.Law s) (hn : o.h s < 0) :
    HasDerivAt o.scale ((o.scale s)^3 * (o.r s * (conj (o.U s)*o.tide s).re) / 4) s := by
  have hn' : 0 < -o.h s/2 := by linarith
  have hs := Real.sqrt_pos_of_pos hn'
  have hd := ((L.flow_h.neg.div_const 2).sqrt hn'.ne').inv hs.ne'
  simp only [Pi.neg_apply] at hd
  convert! hd using 1
  rw [scale]
  ring

lemma Outgoing.h_neg (h : o.Outgoing p k) (hs : 0 ≤ s) : o.h s < 0 := by
  linarith [(abs_le.mp (h.negative s hs)).2]

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
