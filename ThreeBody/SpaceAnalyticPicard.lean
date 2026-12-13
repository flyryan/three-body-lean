module

public import ThreeBody.SpaceAnalyticBounds

/-! # Picard iteration on a complex disk with estimates uniform in its center -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}
  {a : ℂ} {x : F} {f : ℕ → ℂ → F}

structure PicardChain (G : F → F) (a : ℂ) (r : ℝ) (x : F) (f : ℕ → ℂ → F) : Prop where
  start : f 0 = fun _ => x
  center : ∀ m, f m a = x
  step : ∀ m, ∀ z ∈ ball a r, HasDerivAt (f (m+1)) (G (f m z)) z

lemma DiscBound.chain [CompleteSpace F] (h : DiscBound G A r) (a : ℂ) (x : F) :
    ∃ f : ℕ → ℂ → F, PicardChain G a r x f := by
  let B := {g : ℂ → F // DifferentiableOn ℂ g (ball a r) ∧ g a = x}
  have hs (g : B) : ∃ p : B, ∀ z ∈ ball a r, HasDerivAt p.val (G (g.val z)) z := by
    have hd := h.smooth.comp_differentiableOn g.property.1
    obtain ⟨p, hp, hdp⟩ := hd.isExactOn_ball.with_val_at a x
    exact ⟨⟨p, fun z hz => (hdp z hz).differentiableAt.differentiableWithinAt, hp⟩, hdp⟩
  choose step hstep using hs
  let b : B := ⟨fun _ => x, differentiableOn_const _, rfl⟩
  let u : ℕ → B := fun m => step^[m] b
  refine ⟨fun m => (u m).val, rfl, fun m => (u m).property.2, ?_⟩
  intro m z hz
  have he : u (m+1) = step (u m) := Function.iterate_succ_apply' step m b
  rw [he]
  exact hstep (u m) z hz

lemma PicardChain.bound (H : PicardChain G a r x f) (h : DiscBound G A r)
    (hx : ‖x‖ ≤ 1) (m : ℕ) : ∀ z ∈ ball a r, ‖f m z‖ ≤ 2 := by
  induction m with
  | zero =>
    intro z _
    rw [H.start]
    exact hx.trans (by norm_num)
  | succ m ih =>
    intro z hz
    have hm := (convex_ball a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (H.step m w hw).hasDerivWithinAt)
      (fun w hw => h.size _ (ih w hw)) (mem_ball_self h.pos) hz
    rw [H.center] at hm
    have hz' : ‖z - a‖ ≤ r := (show ‖z - a‖ < r by simpa [mem_ball, dist_eq_norm] using hz).le
    have hk := (mul_le_mul_of_nonneg_left hz' (zero_le_one.trans h.large)).trans h.step
    linarith [norm_le_norm_sub_add (f (m+1) z) x]

lemma PicardChain.increment (H : PicardChain G a r x f) (h : DiscBound G A r)
    (hx : ‖x‖ ≤ 1) (m : ℕ) : ∀ z ∈ ball a r,
    ‖f (m+1) z - f m z‖ ≤ (1/2 : ℝ)^m := by
  induction m with
  | zero =>
    intro z hz
    have hm := (convex_ball a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (H.step 0 w hw).hasDerivWithinAt)
      (fun w hw => h.size _ (H.bound h hx 0 w hw)) (mem_ball_self h.pos) hz
    rw [H.center] at hm
    rw [H.start, pow_zero]
    have hz' : ‖z - a‖ ≤ r := (show ‖z - a‖ < r by simpa [mem_ball, dist_eq_norm] using hz).le
    exact hm.trans (((mul_le_mul_of_nonneg_left hz'
      (zero_le_one.trans h.large)).trans h.step).trans (by norm_num))
  | succ m ih =>
    intro z hz
    have hm := (convex_ball a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => ((H.step (m+1) w hw).sub (H.step m w hw)).hasDerivWithinAt)
      (fun w hw => (h.lip _ _ (H.bound h hx (m+1) w hw) (H.bound h hx m w hw)).trans
        (mul_le_mul_of_nonneg_left (ih w hw) (zero_le_one.trans h.large)))
      (mem_ball_self h.pos) hz
    simp only [Pi.sub_apply, H.center, sub_self, sub_zero] at hm
    have hz' : ‖z - a‖ ≤ r := (show ‖z - a‖ < r by simpa [mem_ball, dist_eq_norm] using hz).le
    rw [pow_succ]
    exact hm.trans (h.contraction (by positivity) hz')

end ThreeBody.Space
