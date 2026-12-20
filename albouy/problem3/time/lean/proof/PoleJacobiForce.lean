import PoleJacobiChoice

/-! Physical equations in the chart at one chart point. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}


def accel (p : Site) (w : Space) :=
  (-p.κ / len w.2.1^3) • w.2.1 + w.1^2 • p.tide w

lemma Legal.inner (d : p.Legal w) :
    xRead (p.m.drift (p.phase w)).2 = p.accel w := by
  have a := p.m.actual_force d.apart (p.pair w.2.2.1 (p.Vout w))
  rw [p.read] at a
  rw [phase,a,xRead,RealPhase.Triple.ex]
  simp only [RealPhase.Data.acceleration,first,second,third]
  rw [sub_eq_add_neg (p.Y w),←neg_smul,d.pull,d.pull]
  unfold accel tide
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RealPhase.Data.pull,
    RealPhase.len,κ,M,len]
  ring

lemma x_deriv {q : ℝ → RealPhase.Point} {v : RealPhase.Point} (a : HasDerivAt q v 0) :
    HasDerivAt (fun t => xRead (q t)) (xRead v) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [xRead,RealPhase.at_x]
  exact hasDerivAt_pi.mp a _

lemma y_deriv (p : Site) {q : ℝ → RealPhase.Point} {v : RealPhase.Point}
    (a : HasDerivAt q v 0) :
    HasDerivAt (fun t => p.yRead (q t)) (p.yRead v) 0 := by
  have b : HasDerivAt (fun t => RealPhase.edgeAt (q t) .y) (RealPhase.edgeAt v .y) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simp only [RealPhase.at_y]
    exact hasDerivAt_pi.mp a _
  exact b.add ((x_deriv a).const_smul p.α)

def isJoint (p : Site) (s : RealPhase.State) :=
  p.joint (xRead s.1) (p.yRead s.1) (xRead s.2) (p.yRead s.2)

theorem restore (p : Site) (s : RealPhase.State) :
    p.m.restore s =
    (p.triple (xRead s.1) (p.yRead s.1),p.triple (xRead s.2) (p.yRead s.2)) := by
  rw [RealPhase.Data.restore,←p.combine,←p.combine,p.repack,p.repack]

theorem read_joint (p : Site) (s : RealPhase.State) (a : p.m.restore s ∈ p.m.shell p.h p.L) :
    p.isJoint s := by
  rw [p.restore] at a
  obtain ⟨_,e,j⟩ := a
  exact ⟨(p.total _ _ _ _).symm.trans e,(p.angular _ _ _ _).symm.trans j⟩

end
end Three.PoleChart.Site
