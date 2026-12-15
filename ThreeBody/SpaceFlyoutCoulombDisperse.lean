module

public import ThreeBody.SpaceFlyoutCoulombKinematics

/-! # Velocity limits in dispersed motion with one linear separation -/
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
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

lemma relative_acceleration (ht : j.T ≤ t) {v : ℝ} (hv : 0 < v)
    (hr : v*t ≤ lengthAt f t) :
    ‖pair (M.accel (f t))‖ ≤
      (gm M/v^2 + 2*Detection.attraction M/j.c^2) / t^2 := by
  rw [Ejection.relative_accel,add_div,div_div,div_div,←mul_pow,←mul_pow]
  apply (norm_add_le _ _).trans
  rw [norm_neg,norm_smul_of_nonneg (gm_pos M).le]
  refine add_le_add ?_ (Ejection.disturbance_le M (mul_pos j.hc (j.pos ht)) (j.sep t ht))
  exact (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size (mul_pos hv (j.pos ht)) hr)
    (gm_pos M).le).trans (le_of_eq (by ring))

lemma fast (hh : 0 < j.limit) :
    ∃ U : E, Tendsto (fun t => pair (deriv f t)) atTop (𝓝 U) := by
  let v := √(2*j.limit)/2
  have hw := Real.sqrt_pos.mpr (mul_pos two_pos hh)
  have hv : 0 < v := div_pos hw two_pos
  obtain ⟨T,hT⟩ := eventually_atTop.1 (j.late.and ((j.linear hh.le).eventually
    (lt_mem_nhds (show v < √(2*j.limit) from half_lt_self hw))))
  have hp (t) (ht : T ≤ t) := j.pos (hT t ht).1
  have ha := add_pos (div_pos (gm_pos M) (sq_pos_of_pos hv))
    (div_pos (mul_pos two_pos (Detection.positive_attraction M)) (sq_pos_of_pos j.hc))
  obtain ⟨U,hU,_⟩ := BoundedPair.power_tail (m:=fun t => pair (deriv f t)) (n:=1)
    (T:=T) (p:=fun t => t) (q:=fun _ => (1:ℝ)) (by decide) ha zero_lt_one hp
    tendsto_id (fun _ _ => le_rfl) (fun t _ => hasDerivAt_id' t) (by
      intro t ht
      obtain ⟨hs,hr⟩ := hT t ht
      have he := ((lt_div_iff₀ (hp t ht)).mp hr).le
      have ho := j.ordinary hs ((mul_pos hv (hp t ht)).trans_le he)
      exact ⟨_,pair_deriv ((j.law hs).regular ho).2.2,j.relative_acceleration hs hv he⟩)
  exact ⟨U,hU⟩

lemma slow (hh : j.limit = 0) :
    Tendsto (fun t => pair (deriv f t)) atTop (𝓝 0) := by
  have hc := (j.energy.add ((j.leaves hh.ge).const_div_atTop (gm M))).const_mul 2
  rw [hh,zero_add,mul_zero] at hc
  have hl := hc.sqrt
  rw [Real.sqrt_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply hl.congr'
  filter_upwards [j.late,j.outward hh.ge] with t ht hx
  have hi := RadialPhase.instant_eq (j.law ht) (j.ordinary ht hx.2.1)
  simp only [hi,specific,lengthAt,Detection.innerRadius,sub_add_cancel]
  rw [mul_div_cancel₀ _ two_ne_zero,Real.sqrt_sq (norm_nonneg _)]

theorem vectors (hh : 0 ≤ j.limit) :
    ∃ U : E, ‖U‖ = √(2*j.limit) ∧
      Tendsto (fun t => pair (deriv f t)) atTop (𝓝 U) ∧
      Tendsto (fun t => t⁻¹ • pair (f t)) atTop (𝓝 U) := by
  have hv : ∃ U : E, Tendsto (fun t => pair (deriv f t)) atTop (𝓝 U) := by
    rcases hh.eq_or_lt with h|h
    · exact ⟨_,j.slow h.symm⟩
    exact j.fast h
  obtain ⟨U,hU⟩ := hv
  have hi : ∀ᶠ t in atTop, HasDerivAt (fun t => pair (f t)) (pair (deriv f t)) t := by
    filter_upwards [j.late,j.outward hh] with t ht hx
    exact pair_deriv ((j.law ht).regular (j.ordinary ht hx.2.1)).2.1.hasDerivAt
  have hy := RadialPhase.limiting_ray hi hU
  refine ⟨U,tendsto_nhds_unique (hy.norm.congr' ?_) (j.linear hh),hU,hy⟩
  filter_upwards [j.late] with t ht
  rw [norm_smul_of_nonneg (inv_pos.mpr (j.pos ht)).le,inv_mul_eq_div]
  rfl

end Channel

end Tidal.LongRange

end ThreeBody.Space
