module

public import ThreeBody.EscapeTideSegment

/-! # Far-field estimates for the Jacobi forces with one fixed explicit constant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {x y x' y' z w d : ℂ} {R B t : ℝ}

namespace Tide

lemma paired (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hx' : ‖x'‖ ≤ 100)
    (hy : R ≤ y.im) (hy' : R ≤ y'.im) :
    ‖pull (y - (1/2:ℝ) • x) - pull (y' - (1/2:ℝ) • x')‖ +
    ‖pull (y + (1/2:ℝ) • x) - pull (y' + (1/2:ℝ) • x')‖ ≤
    64/R^3 * (‖y-y'‖ + 1/2*‖x-x'‖) := by
  obtain ⟨hm,hp⟩ := far hR hx hy
  obtain ⟨hm',hp'⟩ := far hR hx' hy'
  have hr : 0 < R := by linarith only [hR]
  have h₁ := pull_diff hr hm hm'
  have h₂ := pull_diff hr hp hp'
  rw [show y - (1/2:ℝ) • x - (y' - (1/2:ℝ) • x') =
    (y-y') - (1/2:ℝ) • (x-x') by module] at h₁
  rw [show y + (1/2:ℝ) • x - (y' + (1/2:ℝ) • x') =
    (y-y') + (1/2:ℝ) • (x-x') by module] at h₂
  have h₃ := add_le_add (norm_sub_le (y-y') ((1/2:ℝ) • (x-x')))
    (norm_add_le (y-y') ((1/2:ℝ) • (x-x')))
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h₃
  have h₄ := add_le_add h₁ h₂
  rw [← mul_add] at h₄
  exact (h₄.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans_eq (by ring)

lemma inner_tidal (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hx' : ‖x'‖ ≤ 100)
    (hy : R ≤ y.im) : ‖TF x y - TF x' y‖ ≤ 16/R^3 * ‖x-x'‖ := by
  have hh := paired hR hx hx' hy hy
  rw [sub_self,norm_zero,zero_add] at hh
  rw [TF,TF,← smul_sub,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),sub_sub_sub_comm]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans hh)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

lemma absorb {A C : ℝ} (hr : 0 < R) (hAC : A ≤ C) (i : ℕ) (d : ℂ) :
    A/R^i*‖d‖ ≤ C/R^i*‖d‖ :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAC (by positivity)) (norm_nonneg _)

end Tide

theorem tide_bound (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hy : R ≤ y.im) :
    ‖TF x y‖ ≤ 20000/R^3 := by
  have hr : 0 < R := by linarith only [hR]
  have hh := Tide.inner_tidal hR hx (by simp : ‖(0:ℂ)‖ ≤ 100) hy
  rw [show TF 0 y = 0 by simp [TF],sub_zero,sub_zero] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem tide_diff (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hx' : ‖x'‖ ≤ 100)
    (hy : R ≤ y.im) (hy' : R ≤ y'.im) :
    ‖TF x y - TF x' y'‖ ≤ 20000/R^3 * ‖x-x'‖ + 20000/R^4 * ‖y-y'‖ := by
  have hr : 0 < R := by linarith only [hR]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (TF x' y) _).trans (add_le_add ?_ ?_)
  · exact (Tide.inner_tidal hR hx hx' hy).trans (Tide.absorb hr (by norm_num) _ _)
  · refine (Tide.outer_tidal hR hx' hy hy').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 192/R^4)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem gravity_diff (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hx' : ‖x'‖ ≤ 100)
    (hy : R ≤ y.im) (hy' : R ≤ y'.im) :
    ‖GF x y - GF x' y'‖ ≤ 20000/R^3 * (‖x-x'‖ + ‖y-y'‖) := by
  have hr : 0 < R := by linarith only [hR]
  have hh := Tide.paired hR hx hx' hy hy'
  rw [GF,GF,← smul_sub,norm_smul,Real.norm_eq_abs,
    show |(-3/2:ℝ)| = 3/2 by norm_num,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hh)
    (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  rw [← mul_assoc,← mul_div_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (by linarith only [norm_nonneg (x-x')]) (by positivity) (by positivity)

end ThreeBody.Release.Escape
