module

public import ThreeBody.SpaceFlyoutWaveCoordinates

/-! # Energy, normalized spin and angular speed -/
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

lemma pos : 0 < o.scale s := scale_pos L.neg
lemma ne : (o.scale s:ℂ) ≠ 0 := by exact_mod_cast L.pos.ne'

lemma norm_u : (o.code q k s).ρ = o.r s / o.scale s^2 := by
  rw [State.ρ,code];dsimp
  rw [norm_div,Complex.norm_of_nonneg L.pos.le,div_pow,L.modulus]

lemma scaled_two : ‖(o.code q k s).u‖^2 + ‖(o.code q k s).v‖^2 = 1 := by
  change (o.code q k s).ρ+‖o.aux q s‖^2=1
  rw [L.norm_u,L.aux_energy]
  have hh := scale_sq L.neg
  have hs := L.pos
  field_simp
  linear_combination 2*o.r s * hh

lemma spin_part :
    (conj (o.code q k s).u * (o.code q k s).v).im = o.j s/(2*o.scale s) := by
  rw [L.aux_turn,code]
  dsimp only
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.div_ofReal_im]
  ring

lemma theta : (o.code q k s).θ = o.H s/o.scale s := by
  rw [State.θ,L.spin_part,L.balance]
  change 3*k/(4*o.scale s)-_ = _
  ring

lemma psi : (o.code q k s).ψ = o.omega s*o.scale s := by
  rw [State.ψ,L.norm_u,L.theta,omega]
  change _ * (o.scale s^2/o.R s)^2 = _
  have hs := L.pos
  field_simp

lemma ratio_eq : (o.code q k s).ratio = o.X s/(2*o.R s) := by
  rw [State.ratio,code,←L.square]
  dsimp only
  push_cast
  have hn := L.ne
  have hr := L.R_ne
  field_simp

end Ready

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
