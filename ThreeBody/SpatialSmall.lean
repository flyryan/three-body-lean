module

public import ThreeBody.SpatialShrink

/-! # A local series step with a known error allowance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

lemma half_width (hd : 0 < δ) (hu : |u| ≤ 1/2) : |expanded δ u| ≤ δ := by
  have hu' : |u| < 1 := hu.trans_lt (by norm_num)
  have hh : (1:ℝ)/2 ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hx {x : ℝ} (hx : |x| < 1) (hx' : x ≤ 1/2) : expanded δ x ≤ δ := by
    apply ((expanded_strict hd).monotoneOn (abs_lt.mp hx) hh hx').trans
    rw [expanded,show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num]
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    nlinarith only [mul_le_mul_of_nonneg_left he hd.le]
  refine abs_le.mpr ⟨?_,hx hu' (abs_le.mp hu).2⟩
  rw [←neg_le_neg_iff,neg_neg,←expanded_neg]
  exact hx (by rwa [abs_neg]) (neg_le.mpr (abs_le.mp hu).1)

lemma Bounded.tail (hv : Bounded M e v) (hu : |u| ≤ 1/2) (N : ℕ) :
    ‖v (expanded (width M e) u) - partialState (coeffs M e (v 0)) u N‖ ≤ 6*(1/2:ℝ)^N := by
  obtain ⟨F,hf,hb,hc,he⟩ := full_disk M e v hv.deriv hv.bound
  have hu' : |u| < 1 := hu.trans_lt (by norm_num)
  have hh := sum_decode hc hf hu' (he _ hu')
  have hd : Tendsto (partialState (coeffs M e (v 0)) u) atTop
    (𝓝 (v (expanded (width M e) u))) := hh.tendsto_sum_nat
  rw [←dist_eq_norm,dist_comm,show 6*(1/2:ℝ)^N = 3*(1/2:ℝ)^N/(1-1/2) by ring]
  refine dist_le_of_le_geometric_of_tendsto (1/2) 3 (by norm_num) ?_ hd N
  intro n
  rw [partialState,partialState,Finset.sum_range_succ,dist_self_add_right,norm_smul,
    Real.norm_eq_abs,abs_pow,mul_comm (3:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _) (bound_decode hc hf hb n)
    (norm_nonneg _) (by positivity)

/-- The step uses just the approximate center and a finite recurrence. -/
def advance (M : Masses) (e : ℝ) (N : ℕ) (u : ℝ) (B : Sphere) : Sphere :=
  partialState (coeffs M e (shrink B)) u N

theorem local_error (hv : Bounded M e v) (ha : sq (v s) = 1)
    (hu : |u| ≤ 1/2) (N : ℕ) (B : Sphere) :
    ‖v (s + expanded (width M e) u) - advance M e N u B‖ ≤
      5 * ‖v s - B‖ + 6*(1/2:ℝ)^N := by
  obtain ⟨w,h₀,hw⟩ := ball_flow M e (shrink_ball B)
  have h := (hv.shift s).short hw (half_width (width_pos M e) hu)
  rw [add_zero,h₀] at h
  have h₁ := hw.tail hu N
  rw [h₀] at h₁
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w (expanded (width M e) u)) _).trans
  apply add_le_add _ h₁
  linarith only [h,shrink_near ha B,norm_nonneg (v s - B)]

end Steps

end ThreeBody.Space
