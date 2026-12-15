module

public import ThreeBody.SpaceFlyoutShiftPath

/-! # A lifted oscillator for untuned ordinary arcs -/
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
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s p k : ℝ} {z w m n v : ℂ} {x y : E}
open Wave.Orbit

namespace OpenPath
variable {o : Orbit}

lemma seed_at (h : OpenPath o p k) :
    o.X 0 = seed^2 := by
  rw [Orbit.X,Orbit.frame,Orbit.R,h.launch_x,h.launch_y,mul_one]
  have hm : ‖(300 + 400*Complex.I:ℂ)‖ = 500 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  rw [hm,seed_sq,map_div₀,Complex.conj_ofReal]
  norm_num [map_ofNat]
  ring

theorem lift (h : OpenPath o p k) :
    ∃ q, q 0 = seed ∧ ∀ s ≥ 0, o.Lift q s := by
  obtain ⟨q,q₀,hq⟩ := root_exists (fun s hs => (h.law s hs).X_nonzero)
    (fun s hs => (h.law s hs).flow_X) (fun s hs => (h.law s hs).X_velocity_cont)
    h.seed_at.symm
  refine ⟨q,q₀,fun s hs => ⟨h.law s hs,(hq s hs).1,?_⟩⟩
  have hd := (hq s hs).2
  rw [root_rate (h.law s hs) (hq s hs).1] at hd
  exact hd

lemma h_neg (h : OpenPath o p k) (hs : 0 ≤ s) : o.h s < 0 := by
  linarith [(abs_le.mp (h.negative s hs)).2]

variable (h : OpenPath o p k)
include h

lemma R_initial : o.R 0 = 500 := by
  rw [Orbit.R,h.launch_y]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm]
  norm_num [Complex.normSq_apply]

lemma J_initial : o.J 0 = p := by
  rw [Orbit.J,h.R_initial,h.launch_y,h.launch_v]
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

lemma h_initial : o.h 0 = k^2/2-2 := by
  rw [(h.law 0 le_rfl).binding,Orbit.r,h.launch_x,h.launch_u,norm_one,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_one]

lemma initial_scale : o.scale 0 = (frequency k)⁻¹ := by
  rw [Orbit.scale,h.h_initial,frequency,show -(k^2/2-2)/2=1-k^2/4 by ring]

lemma j_initial : o.j 0 = k := by
  rw [Orbit.j,h.launch_x,h.launch_u,map_one,one_mul,Complex.I_mul_im,Complex.ofReal_re]

lemma aux_initial {q : ℝ → ℂ} (hq : q 0 = seed) :
    o.aux q 0 = (k:ℂ)*Complex.I * seed/2 := by
  have hw := h.seed_at
  rw [Orbit.X,h.launch_x,mul_one] at hw
  have hm := root_prod (h.law 0 le_rfl) h.seed_at.symm
  rw [Orbit.r,h.launch_x,norm_one,Complex.ofReal_one] at hm
  rw [Orbit.aux,Orbit.U,hq,hw,h.launch_u]
  linear_combination seed*k*Complex.I/2 * hm

lemma code_initial {q : ℝ → ℂ} (hq : q 0 = seed) : o.code q k 0 = origin p k := by
  simp only [Orbit.code,origin,h.initial_scale,h.aux_initial hq,hq,h.R_initial,h.J_initial,
    Complex.ofReal_inv]
  congr 1 <;> ring_nf
  all_goals rw [inv_inv]

end OpenPath

end Tidal.Shooting.Shift

end ThreeBody.Space
