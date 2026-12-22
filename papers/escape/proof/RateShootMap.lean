import RateShootClear

/-! Near any collision-free straight line with scalene relative velocities the gravitational launch has a scalene exit. -/
namespace Three.RateShoot
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid ExitPlane PathForce TailKernel TailChart TailFlight TailPair LaunchChart
variable {m : Data} {q v b : Point} {x : State} {d g : ℝ} {H : Track}


lemma near (m : Data) (h : Clear x) (a : Scalene x.2) :
    ∀ᶠ z in 𝓝 ((0,x) : Bundle),ExitEntry.Witness m z := by
  obtain ⟨p⟩:=LaunchChart.invert m (one_pow 2) h
  have k : Tendsto (fun z=>top 1 (p.W z)) (𝓝 ((0,x) : Bundle)) (𝓝 x.2) := by
    simpa only [p.W0,top,one_smul] using! (top_at p.anaW 1).continuousAt.tendsto
  filter_upwards [p.points,k.eventually (ExitEntry.near a)] with z u e
  obtain ⟨H,b,c⟩:=u.1
  refine ⟨_,_,H,e,b,?_⟩
  rw [entry_eq (one_pow _),c]
  exact u.2

theorem fits (m : Data) (h : Clear (q,v)) (a : Scalene v) :
    ∀ᶠ d : ℝ in atTop,ExitEntry.fits m (d • q,v) := by
  have t : Tendsto (fun d : ℝ=>(m.G*d⁻¹,(q,v))) atTop (𝓝 ((0,(q,v)) : Bundle)) := by
    simpa using (tendsto_inv_atTop_zero.const_mul m.G).prodMk_nhds
      (tendsto_const_nhds (x:=(q,v)))
  filter_upwards [t.eventually (near m h a),eventually_gt_atTop (0:ℝ)] with d e y
  apply ExitEntry.actual m (inv_pos.mpr y)
  simpa only [ExitEntry.normalize,inv_smul_smul₀ y.ne'] using e

end
end Three.RateShoot
