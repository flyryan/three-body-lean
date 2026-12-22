import ExitCycleEdges

/-! The action of one force on the three directed edges. -/
namespace Three.ExitCycle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def mass (m : Data) : Edge → ℝ
  | .x => m.m₁*m.m₂
  | .y => m.m₂*m.m₃
  | .z => m.m₁*m.m₃

def coeff (m : Data) (i j : Edge) :=
  -(orient i*orient j*ExitPlane.coupling m i j)

def send (m : Data) (v : Point) (g : ℝ) (i : Edge) : V ℝ →ₗ[ℝ] Point :=
  (act m v g i).comp (direct i)

lemma out (m : Data) (v : Point) (g : ℝ) (i j : Edge) (x : V ℝ) :
    cyc (send m v g j x) i = (ExitColumn.wt v g j*coeff m i j) • x := by
  rw [cyc,send,LinearMap.comp_apply,ExitColumn.edge,direct_apply,direct_apply,
    smul_smul,smul_smul,coeff]
  congr 1
  ring

lemma weight (m : Data) (d : i≠j) :
    mass m i * coeff m i j= -(m.m₁*m.m₂*m.m₃) := by
  cases i <;> cases j <;> first | contradiction |
    simp only [mass,coeff,orient,ExitPlane.coupling,Data.leftMass,Data.rightMass];ring

lemma weight_symm (m : Data) (i j : Edge) :
    mass m i * coeff m i j=mass m j * coeff m j i := by
  by_cases e : i=j
  · rw [e]
  rw [weight m e,weight m (Ne.symm e)]

end
end Three.ExitCycle
