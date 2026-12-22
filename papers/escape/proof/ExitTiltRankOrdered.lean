import ExitTiltRankMeasurement

/-! Four response directions from two closed normal tests and the two planar readings. -/
namespace Three.ExitTiltRank
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum ExitTiltRead
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}
  {h : Params → Track}


lemma ordered (p : Scalene v) (d : g≠0) (c : TailChart.Branch m v (offset m v 1) h)
    (n : ExitTransverse.cut v b≠0) (o : isolated l (center v (offset m v 1)))
    (r : e≠l) (s : f≠l) (w : f≠e) :
    ExitDefect.rank m g v b h := by
  obtain ⟨u,vv⟩:=ends
  obtain ⟨T,t,_⟩:=ExitTiltTesters.choice p m (axial v b) ExitTiltTests.left u
  obtain ⟨R,a,_⟩:=ExitTiltTesters.choice p m (axial v b) ExitTiltTests.right vv
  have y:=ExitTiltAxis.sum p b
  have k:=ExitTiltAxis.nontrivial p n
  exact ExitAugment.sufficient p d c rfl (ExitSpinWeights.heights p m g)
    (ExitSpinWeights.edges p m d o r s w) (ExitContacts.physical p m d o r s w)
    (usable p m g T r s w y u) (usable p m g R r s w y vv)
    (ExitTiltTests.separate v T R r s w y k)
    (measure p c b g u t r s w) (measure p c b g vv a r s w)

end
end Three.ExitTiltRank
