import OpenResponseFinal

/-! The shrinking conditions require no continuous choice of solutions. -/
namespace Three.OpenBox
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point}


abbrev towards := 𝓝[>] (0:ℝ)

lemma vanishes : Tendsto (fun t : ℝ => t) towards (𝓝 0) := nhdsWithin_le_nhds

lemma large {Q : ℝ → Point} (a : Tendsto Q towards (𝓝 x)) :
    ∀ᶠ t in towards, smallBox t (t • Q t) := by
  apply eventually_all.mpr
  intro i
  have h := vanishes.mul ((tendsto_pi_nhds.mp a i).pow 2)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with t e u
  change 0 < t at u
  change t * Q t i ^ 2 < 1 at e
  change (t * Q t i)^2 ≤ t
  rw [mul_pow,sq,mul_assoc]
  exact mul_le_of_le_one_right u.le e.le

theorem small (a : ∀ᶠ t in towards, smallBox t (Q t)) : Tendsto Q towards (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [a,vanishes.eventually (gt_mem_nhds (sq_pos_of_pos he))] with t h e
  change Dist.dist (Q t i) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_lt]
  have p := h i
  change t < ε^2 at e
  constructor <;> nlinarith

theorem pair (a : ∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t)) :
    Tendsto Q towards (𝓝 (ExitLine.line s v q)) ∧
    Tendsto (fun t => t • Z t) towards (𝓝 0) := by
  have r := small (Q:=fun t => Q t - ExitLine.line s v q) (a.mono fun _ h => h.2.1)
  refine ⟨?_,small (a.mono fun _ h => h.2.2)⟩
  simpa only [sub_add_cancel,zero_add] using r.add_const (ExitLine.line s v q)

end
end Three.OpenBox
