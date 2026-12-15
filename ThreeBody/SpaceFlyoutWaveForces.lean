module

public import ThreeBody.SpaceFlyoutWaveRelations

/-! # Exact rescaling of the two inverse-square forces -/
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

omit L in
lemma projected_pull (L : o.Law s) (z : ℂ) :
    conj (o.frame s)*pullC (o.y s*z) = pullC z/(o.R s:ℂ)^2 := by
  rw [pullC,pullC,norm_mul,Complex.ofReal_mul,
    show ‖o.y s‖ = o.R s from rfl,frame,map_div₀,Complex.conj_ofReal]
  rw [show conj (o.y s)/(o.R s:ℂ) * (o.y s*z/(o.R s*(‖z‖:ℂ))^3) =
      (conj (o.y s)*o.y s)*z/((o.R s:ℂ)^4*(‖z‖:ℂ)^3) by ring,Complex.conj_mul']
  change (o.R s:ℂ)^2*z/_ = _
  have ht := L.R_ne
  field_simp

lemma cross_ratio : o.y s * (o.code q k s).ratio = o.x s/2 := by
  have hm : o.y s = o.frame s * o.R s := (div_mul_cancel₀ _ L.R_ne).symm
  rw [L.ratio_eq,X,hm]
  have hp := L.R_ne
  field_simp
  rw [L.frame_unit,one_mul]

lemma minus_force :
    conj (o.frame s)*pullC (o.y s-o.x s/2) =
      pullC (1-(o.code q k s).ratio)/(o.R s:ℂ)^2 := by
  rw [←projected_pull L.toLaw,mul_sub,mul_one,L.cross_ratio]

lemma plus_force :
    conj (o.frame s)*pullC (o.y s+o.x s/2) =
      pullC (1+(o.code q k s).ratio)/(o.R s:ℂ)^2 := by
  rw [←projected_pull L.toLaw,mul_add,mul_one,L.cross_ratio]

lemma F_eq : (o.code q k s).F = (o.scale s:ℂ)^4*o.tide s := by
  rw [tide,F,fC,mul_sub,L.minus_force,L.plus_force,State.F]
  simp only [code,Complex.ofReal_div,Complex.ofReal_pow]
  ring

lemma G_eq : (o.code q k s).G = o.scale s^4*o.radial s := by
  rw [radial,G,gC,mul_left_comm _ (-(3/2:ℂ)),mul_add,L.minus_force,L.plus_force,
    ←add_div,←Complex.ofReal_pow,←Complex.ofReal_ofNat (n:=3),
    ←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div,←Complex.ofReal_neg,real_mul_re,
    Complex.div_ofReal_re,State.G]
  simp only [code]
  ring

end Ready

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
