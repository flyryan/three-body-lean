import ExitTransferScale

/-! Through a single chart state, every squared-distance identity is trivial. -/
namespace Three.ExitTransfer
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase}


theorem at_chart (c : m.Motion I z) (i : s∈I) (a : fits m (z s))
    (l : identity I z f) : f=0 := by
  obtain ⟨u,w,k,d,h,t,r,e,g⟩ := a
  have y := match_state c i (TailFlight.ordinary e r (show (1:ℝ)^2=1 by norm_num))
    (show (0:ℝ)∈times 1 d 1 by norm_num [times]) g.symm l
  have p : k≠0 := by
    intro n
    apply m.hG.ne'
    rw [r.coupling,n,zero_mul,zero_mul]
  apply recover r.distance.ne'
  apply ExitUniform.outgoing e p t
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T q
  have v : TailFlight.factor 1 d 1 * (d*T)=T := by
    have dd:=r.distance.ne'
    rw [TailFlight.factor];field_simp
  have j : d*T ∈ times 1 d 1:=by
    change -3 < TailFlight.factor 1 d 1 * (d*T)
    rw [v];linarith
  have o := y _ j
  simp only [run,v,shapes] at o
  rwa [resize_read]

end
end Three.ExitTransfer
