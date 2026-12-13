module

public import ThreeBody.TurnError

/-! # Two-sided quadratic comparison at an arbitrary time

A tangent at the middle shot gives a better estimate of the unsampled
maximum than the square of the full three-shot diameter.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe

variable {f g : ℝ → ℝ} {a b : ℝ}

private theorem support (ha : a ∈ window) (hb : b ∈ window)
    (df : ∀ x ∈ window, HasDerivAt f (g x) x)
    (mono : MonotoneOn g window) :
    g a * (b-a) ≤ f b - f a := by
  have fc : ContinuousOn f window :=
    continuousOn_of_forall_continuousAt fun x hx => (df x hx).continuousAt
  rcases le_total a b with e|e
  · have ss : Icc a b ⊆ window := Icc_subset_Icc ha.1 hb.2
    apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (fc.mono ss) _ _
      a (left_mem_Icc.mpr e) b (right_mem_Icc.mpr e) e
    · exact fun x hx => (df x (ss (interior_subset hx))).differentiableAt.differentiableWithinAt
    intro x hx
    have m := ss (interior_subset hx)
    rw [(df x m).deriv]
    exact mono ha m (interior_subset hx).1
  have ss : Icc b a ⊆ window := Icc_subset_Icc hb.1 ha.2
  have t : f a - f b ≤ g a * (a-b) := by
    apply (convex_Icc b a).image_sub_le_mul_sub_of_deriv_le (fc.mono ss) _ _
      b (left_mem_Icc.mpr e) a (right_mem_Icc.mpr e) e
    · exact fun x hx => (df x (ss (interior_subset hx))).differentiableAt.differentiableWithinAt
    intro x hx
    have m := ss (interior_subset hx)
    rw [(df x m).deriv]
    exact mono m ha (interior_subset hx).2
  linarith only [t]

theorem quadratic_support {c : ℝ} (ha : a ∈ window) (hb : b ∈ window)
    (df : ∀ x ∈ window, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ window, DifferentiableAt ℝ g x)
    (h : ∀ x ∈ Ioo left right, c < deriv g x) :
    f a + g a * (b-a) + c / 2 * (b-a)^2 ≤ f b := by
  let F := fun x => f x - c / 2 * (x-a)^2
  let G := fun x => g x - c * (x-a)
  have dF (x) (hx : x ∈ window) : HasDerivAt F (G x) x := by
    have p := (((hasDerivAt_id' x).sub_const a).pow 2).const_mul (c/2)
    convert (df x hx).fun_sub p using 1
    dsimp [G]
    ring
  have dG (x) (hx : x ∈ window) : HasDerivAt G (deriv g x - c) x := by
    have p := ((hasDerivAt_id' x).sub_const a).const_mul c
    simpa only [mul_one] using (dg x hx).hasDerivAt.fun_sub p
  have m : StrictMonoOn G window := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun x hx => (dG x hx).continuousAt)
    rw [interior_Icc]
    intro x hx
    rw [(dG x (Ioo_subset_Icc_self hx)).deriv]
    exact sub_pos.mpr (h x hx)
  have q := support ha hb dF m.monotoneOn
  simp only [F,G,sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at q
  linarith only [q]

namespace Bounds
variable {S : ℝ → ℝ → ℝ} {floor k : ℝ} (H : Bounds S floor)
include H

theorem parabola (hk : k ∈ band) (ha : a ∈ window) (hb : b ∈ window) :
    S k a + deriv (S k) a * (b-a) - 3/8 * (b-a)^2 ≤ S k b ∧
    S k b ≤ S k a + deriv (S k) a * (b-a) - 29/100 * (b-a)^2 := by
  have df := fun x hx => (H.time k hk x hx).hasDerivAt
  have p := quadratic_support ha hb df (H.bend _ hk) (fun x hx => (H.curvature _ hk x hx).1)
  have q : ∀ x ∈ Ioo left right, 58/100 < deriv (fun t => -deriv (S k) t) x := by
    intro x hx
    rw [((H.bend _ hk x (Ioo_subset_Icc_self hx)).hasDerivAt.fun_neg).deriv]
    linarith only [(H.curvature _ hk x hx).2]
  have v := quadratic_support ha hb (fun x hx => (df x hx).fun_neg)
    (fun x hx => (H.bend _ hk x hx).fun_neg) q
  constructor <;> linarith only [p,v]

/-- Eliminate the unknown time difference by completing the square. -/
theorem height_from_slope (hk : k ∈ band) (hb : b ∈ window) :
    116/100 * (H.top k - S k b) ≤ (deriv (S k) b)^2 := by
  have h := (H.parabola hk hb (H.mem hk)).2
  unfold top
  linarith only [h,sq_nonneg (deriv (S k) b - 58/100 * (H.turn k - b))]

end Bounds
end ThreeBody.Lobe
