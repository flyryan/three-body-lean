module

public import ThreeBody.SpaceFlyoutCoulombOuterEnergy

/-! # A positive limiting frequency in physical time, even at an inner impact -/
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

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
def scale (M : Masses) (e : ℝ) (W : E) := √(-2*level M e W)
def localScale (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) := √(-2*instant M e f t)
def rate (M : Masses) (e : ℝ) (W : E) := scale M e W^3 / gm M
def axis (M : Masses) (e : ℝ) (W : E) := gm M / scale M e W^2
def rel (f : ℝ → Triple3) (t : ℝ) := pair (f t)
def velPair (f : ℝ → Triple3) (t : ℝ) := pair (deriv f t)
def tide (M : Masses) (f : ℝ → Triple3) (t : ℝ) := Bounds.field M (f t)

lemma localScale_eq (ht : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    localScale M e f t = Scattering.root (gm M) (rel f t) (velPair f t) := by
  rw [localScale,Scattering.root,RadialPhase.instant_eq ht ho,specific,rel,velPair]
  congr 1
  ring

namespace Ray
variable (j : Ray M e D f W)
include j

lemma positive : 0 < scale M e W :=
  Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) j.level_neg)

lemma rate_pos : 0 < rate M e W := div_pos (pow_pos j.positive _) (gm_pos M)
lemma axis_pos : 0 < axis M e W := div_pos (gm_pos M) (sq_pos_of_pos j.positive)

lemma scale_sq : scale M e W^2 = -2*level M e W :=
  Real.sq_sqrt (mul_pos_of_neg_of_neg (by norm_num) j.level_neg).le

lemma inward : ∀ᶠ t in atTop, instant M e f t < 0 :=
  (j.energy.limit (by decide)).eventually (gt_mem_nhds j.level_neg)

theorem scale_tracks : Tracks 2 (localScale M e f) (fun _ => scale M e W) := by
  apply Scattering.square_root_rate j.positive
    (Eventually.of_forall fun _ => ⟨Real.sqrt_nonneg _,le_rfl⟩)
  refine (j.energy.error.const_mul (-2)).eq ?_
  filter_upwards [j.inward] with t ht
  change -2*(instant M e f t - level M e W) = localScale M e f t^2 - scale M e W^2
  rw [j.scale_sq,localScale,Real.sq_sqrt
    (mul_pos_of_neg_of_neg (show (-2:ℝ)<0 by norm_num) ht).le]
  ring

lemma scale_bound : Decay 0 (localScale M e f) :=
  Decay.tendsto_bound (j.scale_tracks.limit (by decide))

lemma away : ∀ᶠ t in atTop, scale M e W/2 ≤ localScale M e f t :=
  ((j.scale_tracks.limit (by decide)).eventually (lt_mem_nhds
    (show scale M e W/2 < scale M e W by linarith only [j.positive]))).mono fun _ ht => ht.le

lemma rate_tracks : Tracks 2 (fun t => localScale M e f t^3 / gm M)
    (fun _ => rate M e W) := by
  have hh := j.scale_tracks
  have hb := j.scale_bound
  have ht := (hh.mul hh hb (fixed _)).mul hh (hb.mul hb) (fixed _)
  simpa only [rate,pow_succ,pow_zero,one_mul] using ht.div_const (gm M)

end Ray

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
