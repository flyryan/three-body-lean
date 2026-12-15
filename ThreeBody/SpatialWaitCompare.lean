module

public import ThreeBody.SpatialWaitTime

/-! # Control of event dates for two nearby launches, allowing actual collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {p q : ℝ} {F : Sweep p k} {G : Sweep q l}

lemma finite_control (H : Curve φ) (F : Sweep (φ k) k) (G : Sweep (φ l) l)
    (hs : 0 ≤ s) (hd : 0 < δ) (hk : |k-l| ≤ δ) :
    |F.radius s-G.radius s| ≤ runway (slope (φ k)) s * δ ∧
    |F.α s-G.α s| ≤ runway (slope (φ k)) s*δ*s := by
  have hp := (H.shift F.trial.small G.trial.small).trans
    (mul_le_mul_of_nonneg_left hk (by norm_num))
  rcases le_total (φ k) (φ l) with h|h
  · rw [abs_sub_comm] at hp hk
    have hm := Sweep.match_pair G F h hd hk hp
    rw [abs_sub_comm,abs_sub_comm (F.α s)]
    exact ⟨radius_control hm hs,clocks hm hs⟩
  have hm := Sweep.match_pair F G h hd hk hp
  have ht := mul_le_mul_of_nonneg_right (runway_speed h hs) hd.le
  exact ⟨(radius_control hm hs).trans ht,(clocks hm hs).trans (mul_le_mul_of_nonneg_right ht hs)⟩

lemma price (K : Sweep.Matched F G b δ) (hs : 0 ≤ s) (hu : 1 ≤ T) (h : s ≤ 5*T) :
    runway b s * δ * s ≤ 2500*b*T^2*δ := by
  have hb := K.joint.speed
  have hv : 0 ≤ b := zero_le_one.trans hb
  have hd := K.joint.pos
  have hr := Spacing.upper hb hu (show s ≤ 10*T by linarith)
  calc
    _ ≤ 500*b*T * δ * (5*T) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hr hd.le) h hs (by positivity)
    _ = _ := by ring

lemma date_bound (K : Sweep.Matched F G b δ) (n : ℕ) :
    |F.date n-G.date n| ≤ 7500*b*((n:ℝ)+1)^2*δ := by
  let s := min (F.tick n) (G.tick n)
  have hs := le_min (F.tick_nonneg n) (G.tick_nonneg n)
  have ht : 1 ≤ (n:ℝ)+1 := by simp
  have he := (clocks K (F.tick_nonneg n)).trans (price K (F.tick_nonneg n) ht
    (F.tick_range n).2)
  have hh := price K hs ht ((min_le_left ..).trans (F.tick_range n).2)
  have hl := K.tick_shift n (show s = _ from rfl)
  have hb := K.joint.speed
  have hd := K.joint.pos
  have hp : 0 ≤ 2500*b*((n:ℝ)+1)^2*δ := by
    have hv : 0 ≤ b := zero_le_one.trans hb
    positivity
  have hu := time_lipschitz G (F.tick_nonneg n) (G.tick_nonneg n)
  unfold Sweep.date
  refine (abs_sub_le _ (G.α (F.tick n)) _).trans ?_
  unfold s at hl
  linarith only [he,hh,hl,hp,hu]

theorem compare_date (H : Curve φ) (F : Sweep (φ k) k) (G : Sweep (φ l) l)
    (n : ℕ) (hd : 0 < δ) (hk : |k-l| ≤ δ) :
    |F.date n-G.date n| ≤ 7500*slope (φ k)*((n:ℝ)+1)^2*δ := by
  have hp := (H.shift F.trial.small G.trial.small).trans
    (mul_le_mul_of_nonneg_left hk (by norm_num))
  rcases le_total (φ k) (φ l) with h|h
  · rw [abs_sub_comm] at hp hk ⊢
    exact date_bound (Sweep.match_pair G F h hd hk hp) n
  refine (date_bound (Sweep.match_pair F G h hd hk hp) n).trans ?_
  have hm := monotone_slope h
  gcongr

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
