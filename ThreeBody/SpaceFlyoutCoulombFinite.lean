module

public import ThreeBody.SpaceFlyoutCoulombReturnBand

/-! # A finite score limit determines the exact size law -/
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

open Detection (rho innerRadius outerRadius)
open Ejection (near_pair)
open BoundedPair (binding binding_pos)


lemma cycle_radius_eq (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    radiusAt (Ejection.Cycle.masses M) (Ejection.Cycle.next f) t = radiusAt M f t :=
  congrFun (cycle_radius M f) t

include j

lemma finite_gap (h : ¬Tendsto (score M e f) atTop atTop) :
    ∃ b > 0, ∀ᶠ t in atTop, b*radiusAt M f t ≤ lengthAt f t ∧
      b*radiusAt M f t ≤ separation (f t) := by
  obtain ⟨a,ha,h₀⟩ := j.edge_floor h
  obtain ⟨b,hb,h₁⟩ := j.cycle.edge_floor (by rwa [cycle_score])
  obtain ⟨c,hc,h₂⟩ := j.cycle.cycle.edge_floor (by rwa [cycle_score,cycle_score])
  rw [cycle_radius] at h₁
  rw [cycle_radius,cycle_radius] at h₂
  refine ⟨_,lt_min ha (lt_min hb hc),?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h₀,h₁,h₂] with t ht he hu hv
  have hp := (j.rad_pos ht).le
  rw [split_sep,le_min_iff]
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans he,
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hp).trans hu,
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hp).trans hv⟩

lemma finite_ordinary (h : ¬Tendsto (score M e f) atTop atTop) :
    ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  obtain ⟨_,hb,hl⟩ := j.finite_gap h
  filter_upwards [hl,eventually_ge_atTop (0:ℝ)] with t hv ht
  have hp := mul_pos hb (j.rad_pos ht)
  exact away (hp.trans_le hv.2) (hp.trans_le hv.1)

lemma finite_rate (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Tendsto (fun t => dilationAt M f t/radiusAt M f t) atTop (𝓝 (√(2*e))) := by
  have hh := ((hf.div_atTop j.unbounded).const_add (2*e)).sqrt
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ),j.expanding] with t ht hd
  have hp := j.rad_pos ht
  rw [show 2*e+score M e f t/radiusAt M f t = (dilationAt M f t/radiusAt M f t)^2 by
    rw [score,←j.rad_sq ht]
    field_simp
    ring,Real.sqrt_sq (div_pos hd hp).le]

theorem finite_speed (h : ¬Tendsto (score M e f) atTop atTop) :
    Tendsto (fun t => radiusAt M f t/t) atTop (𝓝 (√(2*e))) := by
  obtain ⟨_,_,hf⟩ := j.finite_level h
  exact Channel.ratio ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => j.radius_rate ht)
    (j.finite_rate hf)

lemma zero_speed (he : e = 0) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Tendsto (fun t => dilationAt M f t/√(radiusAt M f t)) atTop (𝓝 (√a)) := by
  apply hf.sqrt.congr'
  filter_upwards [j.expanding] with t ht
  rw [score,he,mul_zero,zero_mul,sub_zero,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq ht.le]

theorem zero_growth (he : e = 0) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Tendsto (fun t => radiusAt M f t ^ 3/t^2) atTop (𝓝 (9/4*a)) := by
  have ha := ge_of_tendsto hf j.floor
  have hl : Tendsto (fun t => (radiusAt M f t*√(radiusAt M f t))/t)
      atTop (𝓝 (3/2*√a)) := by
    apply Channel.ratio _ ((j.zero_speed he hf).const_mul (3/2))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hp := j.rad_pos ht
    have hy := Real.sqrt_pos.mpr hp
    have hd := j.radius_rate ht
    convert! hd.mul (hd.sqrt hp.ne') using 1
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  have hs := hl.pow 2
  rw [mul_pow,Real.sq_sqrt ((kappa_pos M).trans_le ha).le,
    show (3/2:ℝ)^2*a=9/4*a by ring] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [div_pow,mul_pow,Real.sq_sqrt (j.rad_pos ht).le,pow_succ _ 2]

end Forward

end Tidal.LongRange

end ThreeBody.Space
