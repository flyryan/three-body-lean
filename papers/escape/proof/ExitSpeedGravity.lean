import ExitSpeedLimit

/-! Inverse-square decay at an ordinary separated end. -/
namespace Three.ExitSpeed
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {Q V A : ℝ→ℝ} {u : ℝ}


def flight (v : Point) (z : ℝ→State) :=
  Tendsto (fun t=>t⁻¹ • (z t).1) atTop (𝓝 v)

lemma decay (m : Data) (h : Apart v) (l : flight v z) :
    Tendsto (fun t=>t • (m.G • PathForce.A m (z t).1)) atTop (𝓝 (0:Point)) := by
  have w:=((PathForce.analytic m h).continuousAt.tendsto.comp l).const_smul m.G
  have u := (show Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).smul w
  rw [zero_smul] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
  simp only [Function.comp_apply,PathForce.positive m (inv_pos.mpr p),inv_inv,smul_smul]
  congr 1
  field_simp

theorem velocity (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : flight v z) : Tendsto (fun t=>(z t).2) atTop (𝓝 v) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have u := tendsto_pi_nhds.mp l i
  have r := tendsto_pi_nhds.mp (decay m h l) i
  refine derivative (Q:=fun t=>(z t).1 i) (A:=fun t=>(m.G • PathForce.A m (z t).1) i) u ?_ ?_ r
  · exact j.mono fun _ k=>hasDerivAt_pi.mp (c.first k) i
  apply j.mono
  intro t k
  have a:=c.second k
  rw [TailFlight.drift m (c.ok t k)] at a
  exact hasDerivAt_pi.mp a i

end
end Three.ExitSpeed
