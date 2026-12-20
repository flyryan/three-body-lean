import PoleJacobiForce

/-! A local physical solution and the necessary first derivatives. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}


/-- Ordinary physical-time motion through one point of the chart. -/
structure Passage (p : Site) (w : Space) where
  I : Set ℝ
  q : ℝ → RealPhase.State
  legal : p.Legal w
  zero : 0 ∈ I
  start : q 0 = p.phase w
  run : p.m.Motion I q

theorem Legal.passage (k : p.Legal w) : Nonempty (Passage p w) := by
  obtain ⟨I,q,z,a,b⟩ := p.m.launch k.regular
  exact ⟨⟨I,q,k,z,a,b⟩⟩

namespace Passage
variable (c : Passage p w)

def x (t : ℝ) := xRead (c.q t).1
def y (t : ℝ) := p.yRead (c.q t).1
def v (t : ℝ) := xRead (c.q t).2
def u (t : ℝ) := p.yRead (c.q t).2
lemma x0 : c.x 0 = w.2.1 := by rw [x,c.start];exact (p.unpack _ _).1
lemma v0 : c.v 0 = w.2.2.1 := by rw [v,c.start];exact (p.unpack _ _).1
lemma y0 : c.y 0 = p.Y w := by rw [y,c.start];exact (p.unpack _ _).2
lemma u0 : c.u 0 = p.Vout w := by rw [u,c.start];exact (p.unpack _ _).2

lemma dx : HasDerivAt c.x w.2.2.1 0 := by
  rw [←c.v0]
  exact x_deriv (c.run.first c.zero)
lemma dy : HasDerivAt c.y (p.Vout w) 0 := by
  rw [←c.u0]
  exact p.y_deriv (c.run.first c.zero)
lemma dv : HasDerivAt c.v (p.accel w) 0 := by
  rw [←c.legal.inner,←c.start]
  exact x_deriv (c.run.second c.zero)
lemma cu : ContinuousAt c.u 0 := (p.y_deriv (c.run.second c.zero)).continuousAt

lemma kept : ∀ᶠ t in 𝓝 (0:ℝ), p.joint (c.x t) (c.y t) (c.v t) (c.u t) := by
  have a : p.m.restore (c.q 0) ∈ p.m.shell p.h p.L := by
    rw [c.start,←p.relative,p.m.restore_rel c.legal.enter.1]
    exact c.legal.enter
  filter_upwards [c.run.op.mem_nhds c.zero] with t it
  exact p.read_joint _ ((RealPhase.Data.shell_real p.m p.h p.L).2.1
    c.run.lift c.zero it a)

end Passage

end
end Three.PoleChart.Site
