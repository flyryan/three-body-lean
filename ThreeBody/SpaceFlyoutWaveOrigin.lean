module

public import ThreeBody.SpaceFlyoutWaveEnvelope

/-! # Recovery of the normalized launch state -/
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
  {s t r e p k a b R c d : ℝ} {z w m n v : ℂ} {x y : E}
def frequency (k : ℝ) := √(1-k^2/4)

def origin (p k : ℝ) : State where
  u := (frequency k:ℂ) * Orbit.seed
  v := (k:ℂ)*Complex.I * Orbit.seed/2
  Z := 1/(500*frequency k^2)
  S := p/frequency k
  K := 3*k*frequency k/4

lemma origin_A (p k : ℝ) :
    (origin p k).A = (↑(frequency k-k/2 : ℝ))*Orbit.seed := by
  simp only [origin,State.A]
  push_cast
  linear_combination (k:ℂ)*Orbit.seed/2 * Complex.I_sq

lemma origin_B (p k : ℝ) :
    (origin p k).B = (↑(frequency k+k/2 : ℝ))*Orbit.seed := by
  simp only [origin,State.B]
  push_cast
  linear_combination -(k:ℂ)*Orbit.seed/2 * Complex.I_sq

namespace Orbit.Outgoing
variable {o : Orbit} (h : o.Outgoing p k)
include h

lemma R_initial : o.R 0 = 500 := by
  rw [R,h.launch_y]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm]
  norm_num [Complex.normSq_apply]

lemma J_initial : o.J 0 = p := by
  rw [J,h.R_initial,h.launch_y,h.launch_v]
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

lemma h_initial : o.h 0 = k^2/2-2 := by
  rw [(h.law 0 le_rfl).binding,r,h.launch_x,h.launch_u,norm_one,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_one]

lemma initial_scale : o.scale 0 = (frequency k)⁻¹ := by
  rw [scale,h.h_initial,frequency,show -(k^2/2-2)/2=1-k^2/4 by ring]

lemma j_initial : o.j 0 = k := by
  rw [j,h.launch_x,h.launch_u,map_one,one_mul,Complex.I_mul_im,Complex.ofReal_re]

lemma aux_initial {q : ℝ → ℂ} (hq : q 0 = seed) :
    o.aux q 0 = (k:ℂ)*Complex.I * seed/2 := by
  have hw := h.seed_at
  rw [X,h.launch_x,mul_one] at hw
  have hm := root_prod (h.law 0 le_rfl) h.seed_at.symm
  rw [r,h.launch_x,norm_one,Complex.ofReal_one] at hm
  rw [aux,U,hq,hw,h.launch_u]
  linear_combination seed*k*Complex.I/2 * hm

lemma code_initial {q : ℝ → ℂ} (hq : q 0 = seed) : o.code q k 0 = origin p k := by
  simp only [code,origin,h.initial_scale,h.aux_initial hq,hq,h.R_initial,h.J_initial,
    Complex.ofReal_inv]
  congr 1 <;> ring_nf
  all_goals rw [inv_inv]

end Orbit.Outgoing

end Tidal.Shooting.Wave

end ThreeBody.Space
