module

public import ThreeBody.SpaceFlyoutTuneOutput
public import ThreeBody.SpaceFlyoutKickBounds

/-! # A 31-bit initializer with no trajectory evaluation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
/-- Evaluate the rational virial approximation at a possibly irrational
speed, then approximate this real number to 36 bits. -/
def theory (a : Number) (ha : 1 ≤ a.val) : Number :=
  let u := a.recip (zero_lt_one.trans_le ha)
  let S := (known 1).plus ((known (1/500)).times (u.times u))
  let m := (known (9/5000000)).times S
  let n := (known (6/25/500^4)).times (a.times a)
  ((m.plus n).times u).negate

lemma theory_ok (ha : 1 ≤ a.val) :
    (theory a ha).val = -(Tilt.Kick.candidate a.val / a.val) := by
  unfold theory Tilt.Kick.candidate
  norm_num
  have h := zero_lt_one.trans_le ha
  field_simp
  ring

def seed (a : Number) (ha : 1 ≤ a.val) : ℚ := short (theory a ha) 36

theorem seed_error (ha : 1 ≤ a.val) (hu : a.val ≤ 31) (H : Slow.selects a.val k) :
    |k - (seed a ha:ℝ)| ≤ 42/100000000000 := by
  have h := short_ok (theory a ha) 36
  rw [theory_ok] at h
  obtain ⟨_,_,g⟩ := H
  unfold seed
  have hi := g.precision hu
  rw [←sub_neg_eq_add] at hi
  apply (abs_sub_le _ _ _).trans ((add_le_add hi h).trans ?_)
  norm_num [Search.noise]

theorem seed_speed (ha : 1 ≤ a.val) (hu : a.val ≤ 31) :
    |(tunedSpeed a ha).val - (seed a ha:ℝ)| ≤ (Search.noise 31:ℝ) := by
  have hs : Slow.selects a.val (tunedSpeed a ha).val := (speed_iff ha).mpr rfl
  exact (seed_error ha hu hs).trans (by norm_num [Search.noise])

def zeroSpeed (a : Number) := drive a (known 0)

lemma maximum (a : Number) : 1 ≤ (zeroSpeed a).val := (level a).fast _

def seedEnergy (a : Number) := seed (zeroSpeed a) (maximum a)

lemma correction_size (he : -(2/3) ≤ a.val) :
    |(tunedEnergy a he).1.val - (zeroSpeed a).val| ≤ 1/10000000000 := by
  obtain ⟨⟨D,f,h⟩,hu⟩ := energy_ready he
  let b := (tunedEnergy a he).2.val
  have h₀ : mass.energyOf initial (Tilt.velocity (zeroSpeed a).val 0) = a.val := by
    rw [zeroSpeed,drive_eq,Number.val_known,Rat.cast_zero]
    exact energy he (by norm_num)
  rw [Tilt.energy] at h₀ hu
  have hh := abs_le.mp h.tiny_k
  have h₁ := h.fast
  have h₂ := maximum a
  rw [abs_le]
  constructor
  · by_contra! ha
    have ht := (show -(1/10000000000) >
        (tunedEnergy a he).1.val - (zeroSpeed a).val from ha)
    have hs := mul_lt_mul_of_pos_right ht (show 0 < (tunedEnergy a he).1.val +
        (zeroSpeed a).val by linarith only [h₁,h₂])
    linarith only [hs,h₀,hu,h₁,h₂,sq_le_sq' hh.1 hh.2]
  by_contra! ha
  have hs := mul_lt_mul_of_pos_right ha (show 0 < (tunedEnergy a he).1.val +
      (zeroSpeed a).val by linarith only [h₁,h₂])
  linarith only [hs,h₀,hu,h₁,h₂,sq_nonneg b]

theorem seed_level (he : -(2/3) ≤ a.val) (hu : (zeroSpeed a).val ≤ 31) :
    |(tunedEnergy a he).2.val - (seedEnergy a:ℝ)| ≤ (Search.noise 31:ℝ) := by
  obtain ⟨l,h⟩ := (Slow.at_speed (maximum a)).exists
  have hh := (Slow.speed_control (energy_ready he).1 h).trans
    (div_le_div_of_nonneg_right (correction_size he) (by norm_num))
  exact (abs_sub_le _ l _).trans
    ((add_le_add hh (seed_error (maximum a) hu h)).trans (by norm_num [Search.noise]))

end Tune
end Enclosures

end ThreeBody.Space
