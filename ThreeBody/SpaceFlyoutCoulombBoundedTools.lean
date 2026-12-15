module

public import ThreeBody.SpaceFlyoutCoulombContraction

/-! # Order comparisons retaining the vanishing inner length as a factor -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

open Asymptotics
variable {p q m : ℝ → ℝ} {F H : ℝ → E}

variable {V : Type} [NormedAddCommGroup V] {A : ℝ → V} {v : V}

lemma bounded_tendsto (h : Tendsto A atTop (𝓝 v)) :
    A =O[atTop] (fun _ => (1:ℝ)) := isBigO_const_of_tendsto h one_ne_zero

lemma bounded_decay (h : Decay 0 A) : A =O[atTop] (fun _ => (1:ℝ)) := by
  obtain ⟨b,_,hh⟩ := h
  apply IsBigO.of_bound b
  simpa only [pow_zero,div_one,norm_one,mul_one] using hh

lemma bound_moment (hx : X =O[atTop] p) (hy : Y =O[atTop] q) :
    (fun t => moment (X t) (Y t)) =O[atTop] (fun t => p t * q t) :=
  (IsBigO.of_norm_le (fun t => moment_le (X t) (Y t))).trans (hx.norm_left.mul hy.norm_left)

lemma bound_inner (hx : X =O[atTop] p) (hy : Y =O[atTop] q) :
    (fun t => ⟪X t,Y t⟫) =O[atTop] (fun t => p t * q t) :=
  (IsBigO.of_norm_le (fun t => norm_inner_le_norm (𝕜:=ℝ) (X t) (Y t))).trans
    (hx.norm_left.mul hy.norm_left)

lemma bound_shrink [NormedSpace ℝ V] (ha : A =O[atTop] p)
    (hb : q =O[atTop] (fun _ => (1:ℝ))) :
    (fun t => q t • A t) =O[atTop] p := by simpa only [one_smul] using hb.smul ha

lemma bound_smooth [NormedSpace ℝ V] (ha : A =O[atTop] (fun _ => (1:ℝ)))
    (hb : q =O[atTop] p) :
    (fun t => q t • A t) =O[atTop] p := by simpa only [smul_eq_mul,mul_one] using hb.smul ha

lemma bound_epoch (M : Masses) (W : E)
    (hx : (fun t => epoch M W t^3 • X t) =O[atTop] p) :
    (fun t : ℝ => t^3 • X t) =O[atTop] p := by
  apply (bound_shrink hx (bounded_tendsto ((clock_ratio M W).pow 3))).congr' _ EventuallyEq.rfl
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  rw [smul_smul,div_pow,div_mul_cancel₀ _ (pow_pos ht _).ne']

end Tidal.LongRange

end ThreeBody.Space
