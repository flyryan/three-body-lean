import ExitRareTranslate

/-! A polynomial in ordinary chart readings either vanishes eventually or is eventually nonzero. -/
namespace Three.ExitRare
noncomputable section
open Filter Topology Asymptotics LogShear Real
variable {p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℝ} {f : ℝ×ℝ → ℝ}
  {w : ℝ→ℝ} {F : ℝ→ℝ→ℝ} {P Q : ℝ→ℝ} {s : ℝ}


theorem pair (a : EndShift.pair s P Q) (e : ∃ᶠ t in atTop,P t=0) :
    ∀ᶠ t in atTop,Q t=0 := by
  obtain ⟨G,b,j⟩:=a
  have z : ∃ᶠ t in atTop,G 0 (exp t)=0 := by
    intro d
    apply e
    filter_upwards [tendsto_log_atTop.eventually d,j,eventually_gt_atTop (0:ℝ)] with t y k p
    rwa [exp_log p,k.1] at y
  filter_upwards [tendsto_log_atTop.eventually (represented b z s),j,
    eventually_gt_atTop (0:ℝ)] with t y k p
  rwa [exp_log p,k.2] at y

theorem dichotomy (a : EndShift.pair 0 P P) :
    (∀ᶠ t in atTop,P t=0) ∨ (∀ᶠ t in atTop,P t≠0) := by
  apply or_iff_not_imp_right.mpr
  exact pair a

end
end Three.ExitRare
