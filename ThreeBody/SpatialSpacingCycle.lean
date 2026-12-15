module

public import ThreeBody.SpatialSpacingTransfer

/-! # Replacing one cycle on a collision trajectory with a cycle on the tuned trajectory -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {F : Sweep p k} {G : Sweep q l}

/-- Compare at the lower of the two escape speeds, independently of
which launch was selected first. -/
lemma compare (F : Sweep p k) (G : Sweep q l)
    (n : ℕ) (hd : 0 < δ) (hk : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ)
    (hh : 500*slope p*((n:ℝ)+1)*δ < 1) :
    ((n:ℝ)+1)^2*|swing F n-swing G n| ≤ 162100*slope p*δ := by
  rcases le_total q p with ht|ht
  · have h : slope q ≤ slope p := max_le_max le_rfl (by linarith)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
        (by norm_num : (0:ℝ) ≤ 500)) (by positivity : 0 ≤ (n:ℝ)+1)) hd.le
    exact (swing_bound (Sweep.match_pair F G ht hd hk hp) n (hm.trans_lt hh)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hd.le)
  rw [abs_sub_comm]
  rw [abs_sub_comm] at hp hk
  exact swing_bound (Sweep.match_pair G F ht hd hk hp) n hh

def increment (φ : ℝ → ℝ) (n : ℕ) (k : ℝ) := passSpin φ (n+1) k - passSpin φ n k

lemma swing_eq (n : ℕ) (G : Sweep (φ k) k) :
    increment φ n k = swing G n := by
  rw [increment,passSpin,passSpin,G.measure_eq,G.measure_eq,swing]

lemma count : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

variable (H : Curve φ)

lemma short_error : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(H.contact n-H.tuned))
    atTop (𝓝 0) := by
  apply squeeze_zero (fun n => mul_nonneg (by positivity) (sub_pos.mpr (H.above n)).le)
    _ (count.const_div_atTop 120)
  intro n
  apply (mul_le_mul_of_nonneg_left (H.residual_radius n)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
  have hp : 0 < (n:ℝ)+1 := by positivity
  field_simp
  exact le_rfl

theorem replacement (F : Sweep (φ H.tuned) H.tuned) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^3*(swing F n-increment φ n (H.contact n)))
      atTop (𝓝 0) := by
  let b := slope (φ H.tuned)
  have he := (short_error H).const_mul (500*b)
  have hc := (short_error H).const_mul (162100*b)
  rw [mul_zero] at he hc
  apply squeeze_zero_norm' _ hc
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn
  obtain ⟨G⟩ := H.pull (H.index n).1
  rw [swing_eq n G,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^3)]
  have h₀ : |H.tuned-H.contact n| = H.contact n-H.tuned :=
    (abs_sub_comm _ _).trans (abs_of_pos (sub_pos.mpr (H.above n)))
  have h₁ := H.shift H.result.1 (H.index n).1
  rw [h₀] at h₁
  have h := compare F G n (sub_pos.mpr (H.above n)) h₀.le h₁ (by
    rw [mul_assoc (500*_)];exact hn)
  unfold b
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1)]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
