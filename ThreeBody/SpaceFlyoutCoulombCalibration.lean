module

public import ThreeBody.SpaceFlyoutCoulombSignatures

/-! # Matching the scalar cutoffs to the physical channels -/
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

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
lemma bound_mark (H : MaximalFlight M Q V D f) (h : Outcome D f) :
    BoundMark M (inertiaAt M f) := by
  obtain ⟨_,W,_,_,_,hw,hW,ho,_⟩ := universal H h
  obtain ⟨j⟩ := channel H.flight h.1
  have he := tendsto_nhds_unique hW j.velocity
  subst W
  exact ⟨_,mul_pos (outer_pos M) (sq_pos_of_pos hw),
    _,mul_pos (outer_pos M) (mul_pos (shift_pos M hw) (sq_pos_of_pos hw)),
    pair_log h ho j.outer,read_sigma M hw⟩

lemma fast_mark (j : Forward M e D f) (he : 0 < e)
    (hf : ¬ Tendsto (score M e f) atTop atTop) :
    FastMark M (inertiaAt M f) := by
  obtain ⟨a,ha,hl⟩ := j.finite_level hf
  have hp := mul_pos two_pos he
  have hr := Real.sqrt_pos.mpr hp
  have hk := floor_limit j hl
  refine ⟨_,hp,_,div_pos ((kappa_pos M).trans_le ha) (mul_pos two_pos hr),
    dispersed_log j he hl,?_⟩
  rw [div_pow,mul_pow,Real.sq_sqrt hp.le,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_pos two_pos (kappa_pos M)).le hk 2) hp.le]

lemma slow_mark (j : Forward M e D f) (he : e = 0)
    (hf : ¬ Tendsto (score M e f) atTop atTop) :
    SlowMark M (inertiaAt M f) := by
  obtain ⟨a,_,hl⟩ := j.finite_level hf
  have hk := floor_limit j hl
  have hh := slow_excess j he hl
  rw [he,mul_zero] at hh
  exact ⟨_,pow_le_pow_left₀ (mul_pos (by norm_num) (kappa_pos M)).le
    (by linarith only [hk]) 2,hh⟩

lemma mixed_mark (j : Forward M e D f) (g : Channel M e D f) (he : g.limit = 0) :
    MixedMark M (inertiaAt M f) :=
  ⟨_,mul_pos two_pos (g.grows_positive he),g.excess j he⟩

lemma mixed_physical (g : Channel M e D f) (hh : g.limit = 0) :
    0 < e ∧ Ejected D f ∧ 0 < ‖g.W‖ ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 g.W) ∧
      Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 g.W) ∧ Marginal M f :=
  ⟨g.grows_positive hh,g.escapes,g.hc.trans_le (g.drift hh.le),
    g.velocity,g.outer,g.marginal hh⟩

lemma branch (j : Forward M e D f) (h : Forward.Core M f)
    (hf : Tendsto (score M e f) atTop atTop) :
    Outcome D f ∨ ∃ g : Channel M e D f, g.limit = 0 := by
  rcases j.energy.eq_or_lt with he|he
  · exact Or.inl (j.zero_tight he.symm hf h)
  obtain ⟨g⟩ := channel j.law.toFlight (j.tight he h)
  rcases (g.core_limit j hf h).eq_or_lt with hn|hn
  · exact Or.inr ⟨g,hn⟩
  exact Or.inl (g.stays hn)

end Inertia

end Tidal.LongRange

end ThreeBody.Space
