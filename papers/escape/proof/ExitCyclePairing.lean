import ExitCycleCoefficients

/-! The mass pairing on relative position and velocity vectors. -/
namespace Three.ExitCycle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def probe (m : Data) (X : Edge → V ℝ) : Observe where
  toFun y := (tri fun i=>mass m i*(X i ⋆₃ cyc y i))/m.mass
  map_add' y z := by
    simp only [tri,cyc,PathForce.edge_add,map_add,dot_add]
    ring
  map_smul' a y := by
    simp only [tri,cyc,PathForce.edge_smul,map_smul,dot_mul,RingHom.id_apply,smul_eq_mul]
    ring

lemma probe_apply (m : Data) (X : Edge → V ℝ) (y : Point) :
    probe m X y = (tri fun i=>mass m i*(X i ⋆₃ cyc y i))/m.mass := rfl

lemma read (m : Data) (v : Point) (g : ℝ) (a : tri X=0) (j : Edge) (x : V ℝ) :
    probe m X (send m v g j x)=mass m j*ExitColumn.wt v g j*(X j ⋆₃ x) := by
  rw [probe_apply,div_eq_iff m.mass_pos.ne']
  simp only [tri,out,dot_mul]
  cases j <;> simp only [rot X a,show -(X .x+X .y)=(-1:ℝ) • (X .x+X .y) by
      rw [neg_smul,one_smul],mul_dot,add_dot,Data.mass,mass,coeff,orient,ExitPlane.coupling,
      Data.leftMass,Data.rightMass] <;> ring

end
end Three.ExitCycle
