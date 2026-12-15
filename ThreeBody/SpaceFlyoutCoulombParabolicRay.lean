module

public import ThreeBody.SpaceFlyoutCoulombSight

/-! # A fixed escape direction in the parabolic case -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
open Shooting.Inclined (total angular_vector vector_eq)

namespace Remote
variable (j : Remote M e D f)

lemma rate_control (hc : 0 < c) (hp : 0 < rho M f t)
    (hs : c ≤ radialSpeed M f t*√(rho M f t))
    (hd : HasDerivAt (rho M f) (radialSpeed M f t) t)
    (hh : ‖outerSpin M f t‖ ≤ b) :
    ∃ d, HasDerivAt (fun t => (2*b/c)/√(rho M f t)) d t ∧
      ‖outerSpin M f t‖ / rho M f t^2 ≤ -d := by
  have hr := Real.sqrt_pos.mpr hp
  have hb := (norm_nonneg _).trans hh
  refine ⟨_,(hasDerivAt_const t (2*b/c)).div (hd.sqrt hp.ne') hr.ne',?_⟩
  refine le_trans (b:=(b*(radialSpeed M f t*√(rho M f t))/c)/rho M f t^2) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact hh.trans ((le_div_iff₀ hc).2 (mul_le_mul_of_nonneg_left hs hb))
  apply le_of_eq
  simp only [zero_mul,zero_sub,neg_div,neg_neg]
  field_simp
  ring_nf
  rw [show 4=2*2 by rfl, pow_mul,Real.sq_sqrt hp.le]

include j
variable (he : ¬ Ejected D f)
include he

theorem ray :
    ∃ d : E, ‖d‖ = 1 ∧ Tendsto (sight M f) atTop (𝓝 d) ∧
      ∃ b ≥ 0, ∀ᶠ t in atTop, ‖d-sight M f t‖ ≤ b/√(rho M f t) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (Real.sqrt_pos.mpr
    (mul_pos two_pos (positive_gravity M)))
  obtain ⟨b,hb,hh⟩ := j.angular
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (j.derivatives.and (j.sweep.and (hh.and ((j.speed he).eventually
      (lt_mem_nhds hc')))))
  have hz := (Real.tendsto_sqrt_atTop.comp j.outside).const_div_atTop (2*b/c)
  obtain ⟨d,hl,hk⟩ := remaining (T:=T) (m:=sight M f) hz (by
    intro t ht
    obtain ⟨⟨hp,hd,_⟩,⟨x,hx,hn⟩,hs,hu⟩ := hT t ht
    obtain ⟨a,ha,he⟩ := rate_control hc hp hu.le hd hs
    exact ⟨div_nonneg (by positivity) (Real.sqrt_nonneg _),x,a,hx,ha,by rwa [hn]⟩)
  refine ⟨d,?_,hl,2*b/c,by positivity,eventually_atTop.2 ⟨T,hk⟩⟩
  apply tendsto_nhds_unique hl.norm
  apply tendsto_const_nhds.congr'
  filter_upwards [j.far] with t ht
  exact (unit_sight ht.2.2).symm

theorem aligned (hd : Tendsto (sight M f) atTop (𝓝 d)) :
    Tendsto (fun t => √(rho M f t) • deriv (jacobi M f) t) atTop
      (𝓝 (√(2*Detection.gravity M) • d)) := by
  have hh := (j.speed he).smul hd
  suffices hz : Tendsto (fun t => √(rho M f t) • deriv (jacobi M f) t -
      (radialSpeed M f t * √(rho M f t)) • sight M f t) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using hz.add hh
  obtain ⟨b,_,hb⟩ := j.angular
  apply squeeze_zero_norm'
    _ ((Real.tendsto_sqrt_atTop.comp j.outside).const_div_atTop b)
  filter_upwards [hb,j.far] with t ht h
  have hp := h.2.2
  have hr := Real.sqrt_pos.mpr hp
  rw [mul_comm,←smul_smul,←smul_sub,norm_smul,Real.norm_of_nonneg hr.le,across_norm hp]
  change _ ≤ b/√(rho M f t)
  field_simp
  rw [Real.sq_sqrt hp.le]
  exact mul_le_mul_of_nonneg_left ht hp.le

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space
