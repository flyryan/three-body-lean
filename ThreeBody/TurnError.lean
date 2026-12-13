module

public import ThreeBody.HeightWindow
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A certified peak estimate from three height readings

A finite-difference test alone cannot bound the height between samples.
Use the curvature lower bound to add an explicit quadratic remainder.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe
namespace Bounds

variable {S : ℝ → ℝ → ℝ} {floor k a b c y : ℝ}
variable (H : Bounds S floor)
include H

theorem turn_error (hk : k ∈ band) (hb : b ∈ window) :
    H.top k ≤ S k b + 3/8 * (b - H.turn k)^2 := by
  let p := H.turn k
  let f := fun t => S k t + 3/8 * (t - p)^2
  let g := fun t => deriv (S k) t + 3/4 * (t - p)
  have dg (x) (hx : x ∈ window) :
      HasDerivAt g (deriv (deriv (S k)) x + 3/4) x := by
    have h := ((hasDerivAt_id' x).sub_const p).const_mul (3/4 : ℝ)
    simpa only [mul_one] using (H.bend k hk x hx).hasDerivAt.fun_add h
  have df (x) (hx : x ∈ window) : HasDerivAt f (g x) x := by
    have h := (((hasDerivAt_id' x).sub_const p).pow 2).const_mul (3/8 : ℝ)
    convert (H.time k hk x hx).hasDerivAt.fun_add h using 1
    dsimp [g]
    ring
  have gmono : StrictMonoOn g window := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun x hx => (dg x hx).continuousAt)
    rw [interior_Icc]
    intro x hx
    rw [(dg _ (Ioo_subset_Icc_self hx)).deriv]
    linarith only [(H.curvature k hk x hx).1]
  have zero : g p = 0 := by simp [g, p, H.stationary hk]
  have hp : p ∈ window := H.mem hk
  have fc : ContinuousOn f window :=
    continuousOn_of_forall_continuousAt fun x hx => (df x hx).continuousAt
  have best : f p ≤ f b := by
    rcases le_total b p with le|le
    · have ha : StrictAntiOn f (Icc left p) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fc.mono (Icc_subset_Icc_right hp.2))
        rw [interior_Icc]
        intro x hx
        have hx' : x ∈ window := ⟨hx.1.le,hx.2.le.trans hp.2⟩
        rw [(df x hx').deriv, ← zero]
        exact gmono hx' hp hx.2
      exact ha.antitoneOn ⟨hb.1,le⟩ (right_mem_Icc.mpr hp.1) le
    have hm : StrictMonoOn f (Icc p right) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fc.mono (Icc_subset_Icc_left hp.1))
      rw [interior_Icc]
      intro x hx
      have hx' : x ∈ window := ⟨hp.1.trans hx.1.le,hx.2.le⟩
      rw [(df x hx').deriv, ← zero]
      exact gmono hp hx' hx.1
    exact hm.monotoneOn (left_mem_Icc.mpr hp.2) ⟨le,hb.2⟩ le
  simpa [f,p,top] using best

theorem three_readings (hk : k ∈ band)
    (ha : a ∈ window) (hb : b ∈ window) (hc : c ∈ window)
    (hab : a < b) (hbc : b < c) (h₁ : S k a < S k b) (h₂ : S k c < S k b) :
    S k b ≤ H.top k ∧ H.top k ≤ S k b + 3/8 * (c-a)^2 := by
  have h := (H.peak hk).bracket ha hb hc hab hbc h₁ h₂
  have sq : (b - H.turn k)^2 ≤ (c-a)^2 := by
    have a₁ : 0 ≤ c-a-(b - H.turn k) := by linarith only [h.1,hbc]
    have a₂ : 0 ≤ c-a+(b - H.turn k) := by linarith only [h.2,hab]
    nlinarith only [mul_nonneg a₁ a₂]
  exact ⟨(H.peak hk).maximum hb, (H.turn_error hk hb).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ) ≤ 3/8)) _)⟩

end Bounds

/-- The observable in the program is a decreasing logarithmic radius.
This converts its spread to a bound in the time variable of the graph. -/
structure Clock (x : ℝ → ℝ) : Prop where
  cont : ContinuousOn x window
  diff : DifferentiableOn ℝ x (Ioo left right)
  rate : ∀ t ∈ Ioo left right, deriv x t ≤ -3/4

namespace Clock
variable {x : ℝ → ℝ} {a b : ℝ} (H : Clock x)
include H

theorem falls : StrictAntiOn x window := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) H.cont
  rw [interior_Icc]
  intro t ht
  linarith only [H.rate t ht]

theorem width (ha : a ∈ window) (hb : b ∈ window) (hab : x b ≤ x a) :
    b-a ≤ 4/3 * (x a - x b) := by
  have le : a ≤ b := le_of_not_gt fun g => hab.not_gt (H.falls hb ha g)
  have h : x b - x a ≤ -3/4 * (b-a) := by
    apply (convex_Icc left right).image_sub_le_mul_sub_of_deriv_le H.cont _ _ a ha b hb le
    · rw [interior_Icc]
      exact H.diff
    rw [interior_Icc]
    exact H.rate
  linarith only [h]

end Clock
end ThreeBody.Lobe
