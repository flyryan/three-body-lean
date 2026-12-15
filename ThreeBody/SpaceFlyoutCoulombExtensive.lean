module

public import ThreeBody.SpaceFlyoutCoulombFinite

/-! # When every side grows, the energy fixes the common type -/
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

namespace Forward
variable (j : Forward M e D f)

open Ejection.Cycle (masses)
open Ejection (Ejected)


include j

lemma loose_fast (he : 0 < e) (h : ¬ Tendsto (score M e f) atTop atTop) :
    Separate f := by
  obtain ⟨g⟩ := channel j.law.toFlight (j.loose he h)
  obtain ⟨b,hb,hb'⟩ := j.edge_floor h
  obtain ⟨c,hc,hc'⟩ := j.linear he
  apply g.separate
  by_contra! hh
  have hv : b*c ≤ 0 := by
    apply ge_of_tendsto (g.sublinear hh)
    filter_upwards [hb',hc',eventually_gt_atTop (0:ℝ)] with t ht hu hp
    rw [le_div_iff₀ hp,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu hb.le).trans ht
  exact (mul_pos hb hc).not_ge hv

lemma fades (h : ¬ Tendsto (score M e f) atTop atTop) :
    Tendsto (fun t => M.binding (f t)) atTop (𝓝 0) := by
  obtain ⟨b,hb,hs⟩ := j.finite_gap h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((j.unbounded.const_mul_atTop hb).const_div_atTop (Ejection.weight M)) ?_ ?_
  · filter_upwards [j.finite_ordinary h] with t ht
    exact (Sundman.binding_pos M ht).le
  filter_upwards [eventually_ge_atTop (0:ℝ),hs] with t ht hk
  exact binding_bound M (mul_pos hb (j.rad_pos ht)) hk.1 hk.2

lemma loose_slow (he : e = 0) (h : ¬Tendsto (score M e f) atTop atTop) :
    RelativeVelocity f 0 := by
  have hm := inner_pos M
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ha := ((j.fades h).const_mul 2).div_const (innerMass M)
    rw [mul_zero,zero_div] at ha
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Real.sqrt_zero] using ha.sqrt :
        Tendsto (fun t => √(2*M.binding (f t)/innerMass M)) atTop (𝓝 0))
      (Eventually.of_forall fun _ => norm_nonneg _) _
    filter_upwards [eventually_ge_atTop (0:ℝ),j.finite_ordinary h] with t ht ho
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm,mul_comm]
    have hv := j.kinetic ht ho
    rw [he,mul_zero,zero_add] at hv
    exact (contribution M _).trans hv.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hl := (j.finite_speed h).div_const (√(innerMass M))
  rw [he,mul_zero,Real.sqrt_zero,zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [norm_smul_of_nonneg (inv_pos.mpr ht).le,inv_mul_eq_div,div_right_comm,
    div_le_div_iff_of_pos_right ht,le_div_iff₀ (Real.sqrt_pos.mpr hm)]
  apply le_of_sq_le_sq _ (j.rad_pos ht.le).le
  rw [mul_pow,Real.sq_sqrt hm.le,j.rad_sq ht.le,mul_comm]
  exact contribution M _

theorem loose_labels (h : ¬ Tendsto (score M e f) atTop atTop) :
    (e = 0 ∧ RelativeVelocity f 0 ∧ RelativeVelocity (Ejection.Cycle.next f) 0 ∧
      RelativeVelocity (Ejection.Cycle.next (Ejection.Cycle.next f)) 0) ∨
    (0 < e ∧ Separate f ∧ Separate (Ejection.Cycle.next f) ∧
      Separate (Ejection.Cycle.next (Ejection.Cycle.next f))) := by
  rcases j.energy.eq_or_lt with he|he
  · exact Or.inl ⟨he.symm,j.loose_slow he.symm h,j.cycle.loose_slow he.symm
      (by rwa [cycle_score]),j.cycle.cycle.loose_slow he.symm (by rwa [cycle_score,cycle_score])⟩
  exact Or.inr ⟨he,j.loose_fast he h,j.cycle.loose_fast he (by rwa [cycle_score]),
    j.cycle.cycle.loose_fast he (by rwa [cycle_score,cycle_score])⟩

end Forward

end Tidal.LongRange

end ThreeBody.Space
