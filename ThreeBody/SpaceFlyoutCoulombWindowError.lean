module

public import ThreeBody.SpaceFlyoutCoulombSmoothError

/-! # A bounded outer contribution cannot mask a signal of fixed curvature -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
lemma lip (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t ∧ |q t| ≤ b) :
    ∀ᶠ t in atTop, ∀ u ≥ t, |p u-p t| ≤ b*(u-t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hd
  filter_upwards [eventually_ge_atTop T] with t ht
  intro u hu
  exact norm_image_sub_le_of_norm_deriv_le_segment' (f:=p) (f':=q) (a:=t) (b:=u) (C:=b)
    (fun _ h => (hT _ (ht.trans h.1)).1.hasDerivWithinAt)
    (fun _ h => (hT _ (ht.trans h.1)).2) u (right_mem_Icc.mpr hu)

lemma calm_of_speed (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t)
    (hs : Tendsto q atTop (𝓝 0)) : Calm p := by
  intro h hh
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hb := div_pos hε (show 0 < h+1 by linarith)
  have he : ∀ᶠ t in atTop, |q t| ≤ ε/(h+1) := by
    filter_upwards [Metric.tendsto_nhds.mp hs _ hb] with t ht
    rw [Real.dist_eq,sub_zero] at ht
    exact ht.le
  filter_upwards [lip (hd.and he)] with t ht
  rw [Real.dist_eq,sub_zero]
  apply (ht (t+h) (by linarith)).trans_lt
  rw [add_sub_cancel_left]
  exact (mul_lt_mul_of_pos_left (lt_add_one h) hb).trans_eq
    (div_mul_cancel₀ _ (by linarith))

lemma calm_smooth (hp : Finite p)
    (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t ∧ HasDerivAt q (p₀ t) t)
    (hs : Tendsto p₀ atTop (𝓝 0)) : Calm p :=
  calm_of_speed (hd.mono fun _ ht => ht.1) (speed_zero hp (fun _ => lower_smooth hd hs))

lemma calm_limit (h : Tendsto p atTop (𝓝 a)) : Calm p := by
  intro k _
  simpa only [Function.comp_def,id,sub_self] using
    (h.comp (tendsto_atTop_add_const_right atTop k (tendsto_id (α:=ℝ)))).sub h

lemma Calm.sub (hp : Calm p) (hq : Calm q) : Calm (fun t => p t - q t) := by
  intro k hk
  have hh := (hp k hk).sub (hq k hk)
  rw [sub_zero] at hh
  exact hh.congr fun _ => by ring

lemma Calm.negate (hp : Calm p) : Calm (fun t => -p t) := by
  intro k hk
  have hh := (hp k hk).neg
  rw [neg_zero] at hh
  exact hh.congr fun _ => by ring

lemma Calm.flip (hp : Calm (fun t => p t-q t)) : Calm (fun t => q t-p t) := by
  simpa only [neg_sub] using hp.negate

lemma Calm.midpoint (hp : Calm p) (hh : 0 < h) :
    Tendsto (fun t => p (t+2*h)+p t-2*p (t+h)) atTop (𝓝 0) := by
  have hi := (hp (2*h) (by positivity)).sub ((hp h hh.le).const_mul 2)
  rw [mul_zero,sub_zero] at hi
  exact hi.congr fun _ => by ring

lemma Calm.excludes (hp : Calm p) (hh : 0 < h) (ha : 0 < a) :
    ∀ᶠ t in atTop, ¬ Bent p q a t (t+2*h) := by
  filter_upwards [(hp.midpoint hh).eventually_lt_const
    (mul_pos ha (sq_pos_of_pos hh))] with t ht
  exact fun hb => ht.not_ge (hb.midpoint hh)

end Echo

end Tidal.LongRange

end ThreeBody.Space
