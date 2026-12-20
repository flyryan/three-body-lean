import FastFlowState

/-! A Newtonian passage supplies the derivative without a global orbit in the auxiliary chart. -/
namespace Three.FastFlow
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase FastSlide


theorem raw (p : Site) (f : Phase) : Tracks p.field p.m p.phase f := by
  intro x h
  filter_upwards [smooth p f x h,Site.near h] with w a n t c
  obtain ⟨z⟩ := (n t).passage
  let F := fun y => observe (p.phase y) f
  have i : DifferentiableAt ℝ F w := a (n t)
  have e : DifferentiableAt ℝ F (z.path 0) := z.home.symm ▸ i
  have r := (e.hasFDerivAt.comp_hasDerivAt 0 z.derivative).unique (z.measure f)
  rw [z.home] at r
  have k : DifferentiableAt ℝ F (step p.field c w 0) := by rw [start]; exact i
  have y := k.hasFDerivAt.comp_hasDerivAt 0 (step_zero p.field c w)
  change fderiv ℝ F w (p.field.flow w) = _ at r
  rw [start,map_smul,r,smul_eq_mul] at y
  exact y

open PoleFlat
theorem flat (p : Site) (f : Phase) {l : V ℝ} (o : PlaneGap.compatible l p.L) :
    Tracks (PoleFlat.cut (p:=p) o).field p.m (p.phase ∘ pass (shift l)) f := by
  intro x a
  have v := raw p f _ a
  have h : Tendsto (pass (shift l)) (𝓝 ((0:ℝ),x)) (𝓝 ((0:ℝ),shift l x)) :=
    (pass (shift l)).continuous.continuousAt
  filter_upwards [h.eventually v] with w b j c
  have e (r : ℝ) : pass (shift l) (step (PoleFlat.cut (p:=p) o).field c w r) =
      step p.field c (pass (shift l) w) r := by
    rw [step,step,map_add,map_smul,map_smul,(PoleFlat.cut (p:=p) o).transport]
  simp only [Function.comp_apply,e]
  exact b j c

end
end Three.FastFlow
