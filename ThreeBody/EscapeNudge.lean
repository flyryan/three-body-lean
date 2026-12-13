module

public import ThreeBody.EscapeNudgeSize

/-! # A controlled perturbation on the angular and regularized energy constraints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

open Nudge

theorem spin_step {B h δ : ℝ} {u w y v : ℂ} (hB : 1 ≤ B) (hl : -B ≤ h) (hn : h ≤ 0)
    (hu : B*‖u‖^2 ≤ 1/8) (hy : 1 ≤ ‖y‖) (he : ‖w‖^2-h*‖u‖^2=1)
    (hj : cross u w + 2/3*cross y v = 0) (hd : 0 ≤ δ) (ht : δ ≤ 1/(32*B)) :
    ∃ U W V : ℂ,
      ‖W‖^2-h*‖U‖^2=1 ∧ cross U W + 2/3*cross y V = 0 ∧
      δ ≤ cross u w - cross U W ∧ cross u w - cross U W ≤ 8*δ ∧
      ‖U-u‖ ≤ 12*B*δ ∧ ‖W-w‖ ≤ 12*B*δ ∧ ‖V-v‖ ≤ 12*B*δ := by
  have hp := zero_lt_one.trans_le hB
  have hm := (le_div_iff₀ (by positivity : 0 < 32*B)).mp ht
  have P : Room B h (4*δ) := ⟨hB,hl,hn,by positivity,by linarith only [hm]⟩
  obtain ⟨ha,hb⟩ := P.shifts hu he
  refine ⟨U u w h (4*δ),W u w h (4*δ),adjust y v (shift u w h (4*δ)),
    shell hn he _,?_,?_,?_,(P.small_U hu he).trans_eq (by ring),
    (P.small_W hu he).trans_eq (by ring),(P.small_V hu he hy v).trans_eq (by ring)⟩
  · rw [Nudge.spin hn he,corrected hy]
    linarith only [hj]
  · rw [Nudge.spin hn he]
    linarith only [ha]
  · rw [Nudge.spin hn he]
    linarith only [hb]

/-- Uniform change at fixed outer position y and fixed regularized energy h.
The result holds for every sufficiently small positive displacement, with
a common Lipschitz constant independent of the input state. -/
theorem spin_nudge (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w y v : ℂ) (h : ℝ), -B ≤ h → h ≤ 0 →
      B*‖u‖^2 ≤ 1/8 → 1 ≤ ‖y‖ → ‖w‖^2-h*‖u‖^2 = 1 →
      cross u w + 2/3*cross y v = 0 →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ U W V : ℂ,
        ‖W‖^2 - h*‖U‖^2=1 ∧ cross U W + 2/3*cross y V=0 ∧
        δ ≤ |cross U W - cross u w| ∧ ‖U-u‖ ≤ C*δ ∧ ‖W-w‖ ≤ C*δ ∧ ‖V-v‖ ≤ C*δ := by
  have hp := zero_lt_one.trans_le hB
  refine ⟨12*B,by linarith only [hB],?_⟩
  intro u w y v h hl hn hu hy he hj
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(32*B))] with δ hδ
  obtain ⟨U,W,V,h₁,h₂,h₃,_,h₄,h₅,h₆⟩ :=
    spin_step hB hl hn hu hy he hj hδ.1.le hδ.2.le
  exact ⟨U,W,V,h₁,h₂,by rw [abs_sub_comm]; exact h₃.trans (le_abs_self _),h₄,h₅,h₆⟩

end ThreeBody.Release.Escape
