module

public import ThreeBody.SpaceAnalyticAgreement

/-! # One holomorphic continuation on the full horizontal strip -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- Choose the disk centered at the vertical projection of each point. On
any disk centered on the real line the result agrees with its solution:
uniqueness on the convex intersection suffices. -/
theorem DiscBound.strip (h : DiscBound G A r) {v : ℝ → F}
    (dv : ∀ t, HasDerivAt v (G (v t)) t) (bv : ∀ t, ‖v t‖ ≤ 1) :
    ∃ V : ℂ → F, (∀ t : ℝ, V t = v t) ∧
      (∀ w : ℂ, |w.im| < r → ‖V w‖ ≤ 2) ∧
      ∀ w : ℂ, |w.im| < r → HasDerivAt V (G (V w)) w := by
  choose g hg bg dg using fun t : ℝ => h.disk (t : ℂ) (bv t)
  let V : ℂ → F := fun z => g z.re z
  have hag (a : ℝ) {z : ℂ} (hz : z ∈ ball (a:ℂ) r) : V z = g a z := by
    let s := ball (z.re:ℂ) r ∩ ball (a:ℂ) r
    have hc : (z.re:ℂ) ∈ s := ⟨mem_ball_self h.pos, cast_mem_disk (real_foot hz)⟩
    have hz' : z ∈ s := by
      refine ⟨(vertical_disk z).mpr ?_, hz⟩
      rw [mem_ball, dist_eq_norm] at hz
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z-a)).trans_lt hz
    have he : g z.re z.re = g a z.re := (hg _).trans
      (h.real_eq (hg a) (bg a) (dg a) dv bv _ (real_foot hz)).symm
    have ha : EqOn (g z.re) (g a) s := h.unique
      ((convex_ball _ _).inter (convex_ball _ _)) hc inter_subset_left he
      (fun _ hw => bg _ _ hw.1) (fun _ hw => bg _ _ hw.2)
      (fun _ hw => dg _ _ hw.1) (fun _ hw => dg _ _ hw.2)
    exact ha hz'
  refine ⟨V, ?_, fun w hw => bg w.re _ ((vertical_disk w).mpr hw), ?_⟩
  · intro t
    simpa only [V, Complex.ofReal_re] using hg t
  intro w hw
  have hm := (vertical_disk w).mpr hw
  exact (dg w.re _ hm).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hm).mono (fun _ hz => hag w.re hz))

theorem holomorphic_strip [FiniteDimensional ℂ F] (hG : ContDiff ℂ 1 G) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ → F, (∀ t, HasDerivAt v (G (v t)) t) →
      (∀ t, ‖v t‖ ≤ 1) → ∃ V : ℂ → F,
        DifferentiableOn ℂ V {w | |w.im| < r} ∧
        (∀ t : ℝ, V t = v t) ∧ (∀ w : ℂ, |w.im| < r → ‖V w‖ ≤ 2) := by
  obtain ⟨A,r,h⟩ := disc_bound hG
  refine ⟨r,h.pos,?_⟩
  intro v dv bv
  obtain ⟨V,hv,hb,hd⟩ := h.strip dv bv
  exact ⟨V,fun w hw => (hd w hw).differentiableAt.differentiableWithinAt,hv,hb⟩

end ThreeBody.Space
