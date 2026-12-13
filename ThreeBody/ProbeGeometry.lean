module

public import ThreeBody.ProbeSeparation
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Chord tests at the first and subsequent observation times

The tolerances below are intentionally looser than those in the example.
Only errors in distances and in the first radius enter the decision.
-/
@[expose] public section
noncomputable section
open Real
namespace ThreeBody.Probes

def offset (x : ℝ) := |x - round x|
def chord (x : ℝ) := 2 * sin (π * offset x)
def δ : ℝ := 1 / 10^30

lemma offset_bounds (x : ℝ) : 0 ≤ offset x ∧ offset x ≤ 1/2 :=
  ⟨abs_nonneg _,abs_sub_round x⟩

lemma chord_bounds (x : ℝ) :
    4 * offset x ≤ chord x ∧ chord x ≤ 2 * π * offset x := by
  have hp := pi_pos
  obtain ⟨h₁,h₂⟩ := offset_bounds x
  have ha : 0 ≤ π * offset x := by positivity
  have hb : π * offset x ≤ π/2 := by linarith only [mul_le_mul_of_nonneg_left h₂ hp.le]
  have h := Real.mul_le_sin ha hb
  rw [show (2:ℝ)/π*(π * offset x) = 2 * offset x by field_simp] at h
  unfold chord
  constructor <;> linarith only [h,Real.sin_le ha]

/-- Square of Euclidean distance from (1,0), with the input in turns. -/
theorem chord_sq (x : ℝ) :
    chord x ^ 2 = (cos (2*π*x) - 1)^2 + sin (2*π*x)^2 := by
  have hc : cos (2*(π * offset x)) = cos (2*π*x) := by
    unfold offset
    rw [← mul_assoc,← abs_of_pos (show 0 < 2*π by positivity),← abs_mul,Real.cos_abs]
    rw [show 2*π*(x - round x) = 2*π*x - (round x : ℝ)*(2*π) by ring,
      Real.cos_sub_int_mul_two_pi, abs_of_pos (show 0 < 2*π by positivity)]
  unfold chord
  rw [Real.cos_two_mul'] at hc
  linarith only [hc,Real.sin_sq_add_cos_sq (2*π*x),Real.sin_sq_add_cos_sq (π * offset x)]

lemma inner_test {x d b : ℝ} (ha : |d - chord x| ≤ δ)
    (hb : |b - 2*π*σ| ≤ δ) (h : offset x ≤ inner) : d < b := by
  have hh : 2*π*offset x ≤ 2*π*inner :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have hm : 2*π*inner + 2*δ < 2*π*σ := by
    unfold inner σ δ
    linarith only [two_le_pi]
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,hm,hh,(chord_bounds x).2]

lemma outer_test {x d b : ℝ} (ha : |d - chord x| ≤ δ)
    (hb : |b - 2*π*σ| ≤ δ) (h : outer ≤ offset x) : b < d := by
  have hp : 0 < outer := orders.1.trans orders.2.1
  have h₁ : 0 ≤ π * outer := by positivity
  have h₂ : π*offset x ≤ π/2 := by
    linarith only [mul_le_mul_of_nonneg_left (offset_bounds x).2 pi_pos.le]
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ π*outer by linarith only [h₁,pi_pos]) h₂
    (mul_le_mul_of_nonneg_left h pi_pos.le)
  have hh : (π*outer)^3 ≤ (4*outer)^3 :=
    pow_le_pow_left₀ h₁ (mul_le_mul_of_nonneg_right pi_le_four hp.le) 3
  have hm : 2*π*σ + 2*δ < 2*(π*outer - (4*outer)^3/6) := by
    unfold outer σ δ
    linarith only [two_le_pi]
  unfold chord at ha
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,hm,hh,hs,Real.sin_ge_sub_cube h₁]

lemma later_bounds : 8*(3*outer)+δ < √σ ∧ √σ < 4*(gap-2*outer)-δ := by
  constructor
  · rw [Real.lt_sqrt (by unfold outer σ δ; positivity)]
    norm_num [outer,σ,δ]
  rw [Real.sqrt_lt (by unfold σ; positivity)]
  all_goals norm_num [gap,outer,σ,δ]

theorem later_hit {k : ℕ} (hk : k < 15015) (hc : k ∉ centers) :
    ∃ z ∈ forbidden, ∀ s : ℝ, |s-k| ≤ outer → ∀ d : ℝ,
      |d - chord (phase turns z.1 z.2 s)| ≤ δ → d < √σ := by
  obtain ⟨z,hz,j,hj⟩ := hit hk hc
  refine ⟨z,hz,fun s hs d hd => ?_⟩
  let x := phase turns z.1 z.2 s
  have hx : offset x < 3*outer := (round_le x j).trans_lt (hj s hs)
  linarith only [hx,(abs_le.mp hd).2,later_bounds.1,(chord_bounds x).2,
    mul_le_mul_of_nonneg_right pi_le_four (offset_bounds x).1]

theorem later_miss {k : ℕ} (hc : k ∈ centers) {z : ℕ × ℕ} (hz : z ∈ forbidden)
    {s d : ℝ} (hs : |s-k| ≤ outer) (hd : |d - chord (phase turns z.1 z.2 s)| ≤ δ) :
    √σ < d := by
  let x := phase turns z.1 z.2 s
  have hx : gap - 2*outer < offset x := miss hc hz (round x) hs
  linarith only [hx,(abs_le.mp hd).1,later_bounds.2,(chord_bounds x).1]

end ThreeBody.Probes
