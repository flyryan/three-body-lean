module

public import ThreeBody.SpaceFlyoutPeriSecant
public import ThreeBody.SpatialTuneSecant

/-! # Changes in binding when comparing the same numbered minimum -/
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
open Slow.Sweep

lemma energy_motion {z : ℝ → Point} (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : 1 ≤ a) (hc : ∀ s ≥ 0, Band (runway a s) (z s))
    (hu : ∀ s ≥ 0, System z s) :
    |(z t).h-(z s).h| ≤ 3/(runway a s)^3*(t-s) := by
  rw [←Real.norm_eq_abs]
  apply norm_image_sub_le_of_norm_deriv_le_segment' (f:=fun u => (z u).h)
    (f':=fun u => (z u).dh) (a:=s) (b:=t)
    (fun u h => ((hu u (hs.trans h.1)).energy).hasDerivWithinAt) _
    t (right_mem_Icc.mpr ht)
  intro u h
  have hz := hc u (hs.trans h.1)
  have hw : 0 < runway a s := lt_of_lt_of_le (by norm_num) (runway_floor hb hs)
  have hh := pow_le_pow_left₀ hw.le (runway_mono hb h.1) 3
  have hk := pow_pos hw 3
  have he := (div_le_div₀ (by norm_num : 0 ≤ (11/5:ℝ)) le_rfl hk hh)
  rw [Point.dh,Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul hz.moderate (hz.tidal.trans he) (norm_nonneg _) (by norm_num)).trans
  field_simp
  norm_num

def thermal (F : Sweep p k) (n : ℕ) := F.heat (F.tick n)

variable {F : Sweep p k} {G : Sweep q l}

lemma thermal_shift (K : Matched F G a δ) (n : ℕ) (h₀ : s = min (F.tick n) (G.tick n)) :
    |(thermal F n-thermal G n)-(F.heat s-G.heat s)| ≤ δ/(4*runway a s) := by
  have hu := K.tick_shift n h₀
  rcases le_total (F.tick n) (G.tick n) with h|h
  · rw [min_eq_left h] at h₀
    subst s
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hu
    rw [thermal,thermal,sub_sub_sub_cancel_left,abs_sub_comm]
    exact (energy_motion (F.tick_nonneg n) h K.joint.speed K.joint.second
      K.joint.second_law).trans (motion_error K.joint.speed K.joint.pos (F.tick_nonneg n) hu)
  rw [min_eq_right h] at h₀
  subst s
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
  rw [thermal,thermal,sub_sub_sub_cancel_right]
  exact (energy_motion (G.tick_nonneg n) h K.joint.speed K.joint.first
    K.joint.first_law).trans (motion_error K.joint.speed K.joint.pos (G.tick_nonneg n) hu)

lemma thermal_delta (K : Matched F G a δ) (n : ℕ) :
    |thermal F n-thermal G n| ≤ δ/50 := by
  let z := min (F.tick n) (G.tick n)
  have hs : 0 ≤ z := le_min (F.tick_nonneg n) (G.tick_nonneg n)
  have he : |F.heat z-G.heat z| ≤ 9/500*δ := (K.near hs).temperature
  have hh := thermal_shift K n (s:=z) rfl
  have ha : δ/(4*runway a z) ≤ δ/(4*480) :=
    div_le_div_of_nonneg_left K.joint.pos.le (by norm_num)
      (mul_le_mul_of_nonneg_left (runway_floor K.joint.speed hs) (by norm_num))
  linarith only [he,hh,ha,K.joint.pos,abs_sub_abs_le_abs_sub (thermal F n-thermal G n)
    (F.heat z-G.heat z)]

end Tidal.Shooting.Depth

end ThreeBody.Space
