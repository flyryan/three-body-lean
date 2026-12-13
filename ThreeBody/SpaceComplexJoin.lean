module

public import ThreeBody.SpaceComplexAgreement

/-! # Glue larger translated solutions without shrinking the certified width -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem DiscBound.join {ρ B : ℝ} (h : DiscBound G A r)
    (hp : 0 < ρ) (hB : B ≤ 2) {v : ℝ → F}
    (dv : ∀ t, HasDerivAt v (G (v t)) t) (bv : ∀ t, ‖v t‖ ≤ 1)
    (hdisk : ∀ t : ℝ, ∃ g : ℂ → F, g t = v t ∧
      (∀ z ∈ ball (t:ℂ) ρ, ‖g z‖ ≤ B) ∧
      ∀ z ∈ ball (t:ℂ) ρ, HasDerivAt g (G (g z)) z) :
    ∃ V : ℂ → F, (∀ w : ℂ, |w.im| < ρ → HasDerivAt V (G (V w)) w) ∧
      (∀ t : ℝ, V t = v t) ∧ ∀ w : ℂ, |w.im| < ρ → ‖V w‖ ≤ B := by
  choose g hg bg dg using hdisk
  have bg' (a : ℝ) (z : ℂ) (hz : z ∈ ball (a:ℂ) ρ) : ‖g a z‖ ≤ 2 :=
    (bg a z hz).trans hB
  let V : ℂ → F := fun z => g z.re z
  have hag (a : ℝ) {z : ℂ} (hz : z ∈ ball (a:ℂ) ρ) : V z = g a z := by
    let s := ball (z.re:ℂ) ρ ∩ ball (a:ℂ) ρ
    have hc : (z.re:ℂ) ∈ s := ⟨mem_ball_self hp, cast_mem_disk (real_foot hz)⟩
    have hz' : z ∈ s := by
      refine ⟨(vertical_disk z).mpr ?_, hz⟩
      rw [mem_ball, dist_eq_norm] at hz
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z-a)).trans_lt hz
    have he : g z.re z.re = g a z.re := (hg _).trans
      (h.real_connected hp (hg a) (bg' a) (dg a) dv bv _ (real_foot hz)).symm
    have ha : EqOn (g z.re) (g a) s := h.connected
      ((convex_ball _ _).inter (convex_ball _ _)) hc he
      (fun _ hw => bg' _ _ hw.1) (fun _ hw => bg' _ _ hw.2)
      (fun _ hw => dg _ _ hw.1) (fun _ hw => dg _ _ hw.2)
    exact ha hz'
  refine ⟨V, ?_, ?_, fun w hw => bg w.re _ ((vertical_disk w).mpr hw)⟩
  swap
  · intro t
    simpa only [V, Complex.ofReal_re] using hg t
  intro w hw
  have hm := (vertical_disk w).mpr hw
  exact (dg w.re _ hm).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hm).mono (fun _ hz => hag w.re hz))


end ThreeBody.Space
