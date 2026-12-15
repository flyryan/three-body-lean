module

public import ThreeBody.SpaceFlyoutWaveRates

/-! # Differential equations of the normalized oscillator -/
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
namespace Ready
variable {q : ℝ → ℂ} (L : o.Ready q k s)
include L

lemma flow_u :
    HasDerivAt (fun t => (o.code q k t).u)
      ((o.code q k s).du/(o.scale s:ℂ)) s := by
  convert! L.flow.div L.flow_scale.ofReal_comp L.ne using 1
  rw [State.du,L.psi,Complex.ofReal_mul]
  simp only [code]
  have hn := L.ne
  field_simp
  ring

lemma grav : -(q s/(o.scale s:ℂ))/(o.scale s:ℂ) = (o.h s:ℂ)*q s/2 := by
  have hn := L.ne
  field_simp
  linear_combination -2*q s * L.field_h

lemma flow_v :
    HasDerivAt (fun t => (o.code q k t).v)
      ((o.code q k s).dv/(o.scale s:ℂ)) s := by
  convert! L.aux_rate using 1
  rw [State.dv,L.psi,L.norm_u,L.F_eq,←L.grav]
  simp only [code,map_div₀,Complex.conj_ofReal]
  push_cast
  have hn := L.ne
  field_simp

lemma flow_Z :
    HasDerivAt (fun t => (o.code q k t).Z)
      ((o.code q k s).dZ/o.scale s) s := by
  convert! (L.flow_scale.pow 2).div L.rR L.hR.ne' using 1
  rw [State.dZ,L.norm_u]
  simp only [code]
  norm_num
  have hn := L.pos
  have hr := L.hR
  field_simp

lemma flow_S :
    HasDerivAt (fun t => (o.code q k t).S)
      ((o.code q k s).dS/o.scale s) s := by
  convert! L.flow_scale.mul L.flow_J using 1
  rw [State.dS,L.norm_u,L.G_eq,L.theta]
  simp only [code]
  have hn := L.pos
  have hr := L.hR
  field_simp

lemma flow_K :
    HasDerivAt (fun t => (o.code q k t).K)
      ((o.code q k s).dK/o.scale s) s := by
  have hn := L.pos
  have hd := (hasDerivAt_const s (3*k)).div (L.flow_scale.const_mul 4)
    (show 4*o.scale s ≠ 0 from by positivity)
  convert! hd using 1
  rw [State.dK]
  simp only [code]
  field_simp
  ring

end Ready

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
