module

public import ThreeBody.TiltOuter

/-! # The center of the pair barely moves relative to the distant body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

variable {D : ι → ReleaseData E M} {τ : ι → ℝ}
namespace Remote
variable (H : Remote L D)
include H

lemma acceleration_bound :
    ∀ᶠ i in L, ∀ t ∈ Ico 0 (D i).T,
      ‖y M (M.accel ((D i).q t))‖ ≤ outerCap M * (D i).ε^2 := by
  apply every_site (fun i => ⟨0,left_mem_Ico.mpr (D i).first.time⟩)
  intro τ ht
  have hi i := Ico_subset_Icc_self (ht i)
  have hp : (1:ℝ)/2 < 1 := by norm_num
  filter_upwards [(H.scaled_left hi).eventually (lt_mem_nhds hp),
    (H.scaled_right hi).eventually (lt_mem_nhds hp)] with i hl hr
  exact accel_bound M (D i).small hl hr

lemma displacement : ∀ᶠ i in L, ∀ t ∈ Icc 0 (D i).T,
    |radius M ((D i).q t) - radius M ((D i).q 0)| ≤
      outerCap M * (D i).ε^2 * timeBound M (D i).h₀ ^ 2 / combined M := by
  filter_upwards [H.acceleration_bound] with i hi t ht
  have hn := mul_nonneg (outerCap_pos M).le (sq_nonneg (D i).ε)
  have hd := rest_distance (f := fun t => y M ((D i).q t))
    (g := fun t => y M ((D i).v t)) (D i).first.time hn ht (D i).y_cont
    (by simp [(D i).first.rest,y,x,rightGap])
    (fun _ hx => (axes_deriv M ((D i).first.speed _ hx)).2)
    (fun _ hx => (axes_deriv M ((D i).first.newton _ hx)).2) hi
  rw [radius,radius,← sub_div,abs_div,abs_of_pos (combined_pos M)]
  apply div_le_div_of_nonneg_right _ (combined_pos M).le
  exact (abs_norm_sub_norm_le _ _).trans (hd.trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (D i).first.time.le (D i).first.toContact.time_lt.le 2) hn))

lemma radius_change (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    ∀ᶠ i in L,
        |((D i).ε * radius M ((D i).q (τ i)) - 1) / (D i).ε^3| ≤
        outerCap M * timeBound M (D i).h₀ ^ 2 / combined M := by
  filter_upwards [H.displacement] with i hi
  have hp := (D i).small
  have hw := hi _ (ht i)
  rw [← (D i).initial,← mul_sub,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (pow_pos hp 3)]
  have := combined_pos M
  field_simp
  field_simp at hw
  linarith only [hw]

lemma first_order_radius (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => ((D i).ε * radius M ((D i).q (τ i)) - 1) / (D i).ε) L (𝓝 0) := by
  have hh := (((H.thin.pow 2).const_mul (outerCap M)).mul (H.duration.pow 2)).div_const
    (combined M)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div] at hh
  apply approach hh
  filter_upwards [H.displacement] with i hi
  rw [sub_zero,← (D i).initial,← mul_sub,mul_div_cancel_left₀ _ (D i).small.ne']
  exact hi _ (ht i)

end Remote

end Far

end ThreeBody.Release
