module

public import ThreeBody.SpaceFlyoutWaveForces

/-! # Spin and scale equations without negative separation powers -/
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

lemma uv : (o.code q k s).u * (o.code q k s).v =
    (o.r s:ℂ)*o.U s/(2*o.scale s) := by
  rw [←L.aux_pair,code]
  dsimp only
  ring

lemma χ_eq : (o.code q k s).χ =
    (o.scale s)^3 * (o.r s * (conj (o.U s)*o.tide s).re) / 4 := by
  rw [State.χ,L.uv,L.F_eq,map_div₀,map_mul,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,map_ofNat]
  have hs := L.ne
  rw [show ((o.r s:ℂ)*conj (o.U s)/(2*o.scale s))*((o.scale s:ℂ)^4*o.tide s) =
    ↑((o.scale s)^3*o.r s/2 : ℝ) * (conj (o.U s)*o.tide s) by push_cast;field_simp,
    real_mul_re]
  ring

lemma flow_scale : HasDerivAt o.scale (o.code q k s).χ s := by
  rw [L.χ_eq]
  exact scale_rate L.toLaw L.neg

lemma corr : conj (o.code q k s).u^2*(o.code q k s).F =
    ↑(o.scale s^2 : ℝ)*(conj (o.X s)*o.tide s) := by
  rw [L.F_eq,code]
  dsimp only
  rw [map_div₀,Complex.conj_ofReal,div_pow,←map_pow,L.square,Complex.ofReal_pow]
  have hn := L.ne
  field_simp

lemma flow_j : HasDerivAt o.j (o.code q k s).torque s := by
  rw [State.torque,L.corr,real_mul_im,L.norm_u]
  have hs := L.pos
  convert! torque L.toLaw using 1
  field_simp

lemma field_h : (o.h s:ℂ)*o.scale s^2/2 = -1 := by
  have he : o.h s * o.scale s^2/2 = -1 := by
    linear_combination scale_sq L.neg
  exact_mod_cast he

end Ready

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
