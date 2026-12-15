module

public import ThreeBody.SpaceFlyoutMomentsDates

/-! # Uniform range of the remaining impulse at each turning point -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
def span (p t : ℝ) := 500+p*t
def scale (p t : ℝ) := p*span p t^2

lemma span_pos (hp : 1 ≤ p) (ht : 0 ≤ t) : 0 < span p t := by unfold span; positivity
lemma scale_pos (hp : 1 ≤ p) (ht : 0 ≤ t) : 0 < scale p t := by unfold scale span; positivity

lemma lead_bounds (hp : 1 ≤ p) (hr : 500 ≤ R) :
    9/20 ≤ lead p R ∧ lead p R ≤ 4527/10000 := by
  have hx : 0 < R := by linarith
  have ha : 0 ≤ 3/500 - 2/R := by
    rw [sub_nonneg,div_le_iff₀ hx]
    linarith only [hr]
  have hb : (3/500-2/R)/p^2 ≤ 3/500 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ hp (n:=2),show 0 ≤ 2/R by positivity]
  unfold lead
  constructor <;> linarith only [hb,show 0 ≤ (3/500-2/R)/p^2 by positivity]

lemma convert_range {J : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (hr : 500 ≤ R)
    (hl : 500+9939/10000*p*t ≤ R) (hu : R ≤ 500+100001/100000*p*t)
    (hj : |p*R^2*J-lead p R| ≤ 127/1000000 + 117/100*(1/200)^2) :
    scale p t*J ∈ Icc (4498/10000) (4585/10000) := by
  obtain ⟨ha,hb⟩ := lead_bounds hp hr
  obtain ⟨hc,hd⟩ := abs_le.mp hj
  have hh : 0 < p*R^2*J := by linarith only [ha,hc]
  have hm : 0 < J := pos_of_mul_pos_right hh (by positivity)
  have he : 9939/10000*span p t ≤ R ∧ R ≤ 100001/100000*span p t := by
    unfold span
    constructor <;> linarith only [hl,hu]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ 9939/10000*span p t by unfold span; positivity) he.1 2)
      (show 0 ≤ p*J by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ R by linarith) he.2 2) (show 0 ≤ p*J by positivity)
  unfold scale
  constructor <;> linarith only [ha,hb,hc,hd,h₁,h₂]

theorem scaled (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) (hd : F.radial s = 0)
    (hsat : p ≤ 5/2 ∨ 202 ≤ F.α s) :
    scale p (F.α s)*(target p k-F.spin s) ∈ Icc (4498/10000) (4585/10000) := by
  have hp := F.trial.fast
  have ht := F.ray.nonneg hs
  have hr : 500 ≤ track F s := extent F.trial ht
  obtain ⟨hl,hu⟩ := track_order F hs
  refine convert_range hp ht hr hl hu (stationary F hk hs hd (by norm_num) ?_)
  rcases hsat with h|h
  · linarith only [hr,h]
  linarith only [hl,mul_le_mul_of_nonneg_left h (zero_le_one.trans hp),hp]

theorem at_pass (hk : |k| ≤ 1/100000) (n : ℕ) (hsat : p ≤ 5/2 ∨ 129 ≤ n) :
    scale p (F.date n)*(target p k-Slow.measure n p k) ∈
      Icc (4498/10000) (4585/10000) := by
  rw [F.measure_eq]
  refine scaled F hk (F.tick_nonneg n) (F.v_zero n) (hsat.imp_right ?_)
  intro hn
  have hh : (129:ℝ) ≤ n := by exact_mod_cast hn
  change 202 ≤ F.date n
  linarith only [(calendar F hk n).1,hh]

end Tidal.Shooting.Moments

end ThreeBody.Space
