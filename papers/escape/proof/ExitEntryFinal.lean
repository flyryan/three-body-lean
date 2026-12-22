import ExitEntryScale

/-! Every sufficiently late state enters the chart, assuming the two velocity limits. -/
namespace Three.ExitEntry
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State}


theorem later (m : Data) (a : Scalene v)
    (p : Tendsto (fun t=>t⁻¹ • (z t).1) atTop (𝓝 v))
    (q : Tendsto (fun t=>(z t).2) atTop (𝓝 v)) :
    ∀ᶠ t in atTop,fits m (z t) := by
  filter_upwards [(normalize_limit m p q).eventually (open_entry m a),
    eventually_gt_atTop (0:ℝ)] with t e r
  exact actual m (mul_pos (by norm_num) (inv_pos.mpr r)) e

lemma past_collision (v : Point) : ¬Clear (point v) := by
  intro p
  have w:=p.2 (-4) .x
  have e : (4:ℝ) • v+(-4:ℝ) • v=0:=by rw [neg_smul,add_neg_cancel]
  change RealPhase.dist ((4:ℝ) • v+(-4:ℝ) • v) .x≠0 at w
  have h : edgeAt (0:Point) .x = 0:=funext fun _=>RealPhase.at_x _ _
  rw [e] at w
  simp [RealPhase.dist,h] at w

end
end Three.ExitEntry
