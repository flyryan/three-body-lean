module

public import ThreeBody.SpaceFlyoutWaveLift

/-! # Conservation and energy of the moving quadratic lift -/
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
namespace Lift
variable {q : ℝ → ℂ} (L : o.Lift q s)
include L

lemma modulus : ‖q s‖^2 = o.r s := root_radius L.toLaw L.square
lemma prod : conj (q s)*q s = o.r s := root_prod L.toLaw L.square

lemma aux_pair : 2*q s*o.aux q s = o.r s * o.U s := by
  rw [aux,←L.prod];ring

lemma aux_turn : o.j s = 2*(conj (q s)*o.aux q s).im := by
  rw [L.j_eq,←L.square,map_pow]
  have he : conj (q s)^2*o.U s = 2*(conj (q s)*o.aux q s) := by rw [aux];ring
  rw [he]
  simp

lemma aux_energy : ‖o.aux q s‖^2 = 1+o.h s*o.r s/2 := by
  rw [aux,norm_div,norm_mul,Complex.norm_conj,L.U_norm,div_pow,mul_pow,L.modulus,L.binding]
  norm_num
  have hr := L.hr
  field_simp
  ring

lemma aux_work :
    HasDerivAt o.h (2*(conj (q s*o.aux q s)*o.tide s).re) s := by
  have hw := L.flow_h
  have hi := congrArg (fun z : ℂ => (conj z * o.tide s).re) L.aux_pair
  simp only [mul_assoc,map_mul,map_ofNat,Complex.conj_ofReal] at hi
  rw [←mul_assoc _ _ (o.tide _)] at hi
  have hu : 2*(conj (q s*o.aux q s)*o.tide s).re =
      o.r s * (conj (o.U s)*o.tide s).re := by
    rw [map_mul]
    simpa only [mul_assoc,real_mul_re,←Complex.ofReal_ofNat] using hi
  rw [hu];exact hw

lemma energy_complex :
    conj (o.U s)*o.U s/4 - 1/(o.r s:ℂ) = o.h s/2 := by
  rw [Complex.conj_mul',L.U_norm,L.binding]
  push_cast
  ring

lemma centrifugal : conj (q s)*o.X s/(o.r s:ℂ)^2 = q s/o.r s := by
  rw [←L.square,sq,←mul_assoc,L.prod]
  have hr := L.r_ne
  field_simp

lemma aux_rate :
    HasDerivAt (o.aux q) ((o.h s:ℂ)*q s/2 + o.r s*conj (q s)*o.tide s/2 -
      Complex.I*o.omega s*o.aux q s/2) s := by
  have h := ((conj_rate L.flow).mul L.flow_U).div_const 2
  convert! h using 1
  simp only [aux,map_sub,map_div₀,map_mul,Complex.conj_ofReal,map_ofNat,
    Complex.conj_I,starRingEnd_self_apply]
  linear_combination - (q s) * L.energy_complex + L.centrifugal

end Lift

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
