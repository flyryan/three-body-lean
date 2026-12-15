module

public import ThreeBody.SpaceFlyoutPeriRatio

/-! # A uniform finite-index estimate and the two limiting constants -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
open Sweep
variable (g : Curve φ)

lemma width_square (n : ℕ) : widthAt n*(g.contact n-g.tuned)^2 ≤ 1/10 := by
  let q := 498+9/40*((n:ℝ)+1)
  have hq : 498 ≤ q := by unfold q;exact le_add_of_nonneg_right (by positivity)
  have hp : 0 < q := by linarith only [hq]
  have hw : widthAt n ≤ 2*q := by unfold widthAt q; linarith
  have ha : 0 < g.contact n-g.tuned := sub_pos.mpr (g.above n)
  have hc : g.contact n-g.tuned ≤ 1 := by
    linarith only [(abs_le.mp (g.index n).1).2,(abs_le.mp g.result.1).1]
  have hb : g.contact n-g.tuned ≤ 6/q^2 := g.finite_error n
  have hl := pow_le_pow_left₀ ha.le hb 2
  have ht := mul_le_mul hw hl (sq_nonneg _) (by positivity)
  apply ht.trans
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) hq 3]

/-- The orbit colliding on pass n has limiting separation within a relative
33/(1920+1.8(n+1)) of the tuned orbit's distance on pass n. -/
theorem exchange (F : Sweep (φ g.tuned) g.tuned) (n : ℕ) :
    |exceptional g n / lengthAt F.f (F.date n) - 1| ≤ (33/4)/widthAt n := by
  obtain ⟨G⟩ := g.pull (g.index n).1
  have hu := g.above n
  have hd := sub_pos.mpr hu
  have ht := g.limit.growth (g.index n).1 g.result.1 hu.le
  rw [g.result.2,sub_zero] at ht
  have he := (g.finite n).growth (g.index n).1 g.result.1 hu.le
  rw [(g.index n).2,F.measure_eq] at he
  refine quadratic_defect (late_value G).peri (F.peri n) hd (gain n)
    (width_square g n) ?_ ?_ ?_ (g.matching F n)
  · rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,hd]
  · rw [abs_le]
    constructor <;> linarith only [he.1,he.2,hd]
  · have vh := (g.catalog F).depths n
    rw [show (g.contact n-g.tuned)^2 = (g.tuned-g.contact n)^2 by ring]
    exact vh.1

theorem exchange_limit (F : Sweep (φ g.tuned) g.tuned) :
    Tendsto (fun n => exceptional g n / lengthAt F.f (F.date n)) atTop (𝓝 1) := by
  have ha : Tendsto widthAt atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0:ℝ)<9/20))
  have hb : Tendsto (fun n => exceptional g n / lengthAt F.f (F.date n) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact exchange g F n)
      (ha.const_div_atTop (33/4:ℝ))
  simpa only [sub_add_cancel,zero_add] using hb.add_const 1

theorem same_constant (F : Sweep (φ g.tuned) g.tuned)
    (hr : Average.Realization (φ g.tuned) g.tuned e F.D F.f a) :
    Tendsto (fun n => F.date n^4 * exceptional g n) atTop (𝓝 a) := by
  have hh := scaled g (X:=fun n => F.date n^2) (g.asymptotic F hr)
  rw [mul_pow,Real.sq_sqrt hr.positive.le,show (2:ℝ)^2*a/4 = a by ring] at hh
  simpa only [←pow_mul] using hh

end Tidal.Shooting.Depth

end ThreeBody.Space
