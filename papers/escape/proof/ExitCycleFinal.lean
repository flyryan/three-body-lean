import ExitCyclePairing

/-! Cyclic summation and its three edge components. -/
namespace Three.ExitCycle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def applyAll (m : Data) (v : Point) (g : ℝ) (Z : Edge → V ℝ) : Point :=
  tri fun i=>send m v g i (Z i)

lemma edge_sum (m : Data) (v : Point) (g : ℝ) (Z : Edge → V ℝ) (i : Edge) :
    cyc (applyAll m v g Z) i=tri fun j=>(ExitColumn.wt v g j*coeff m i j) • Z j := by
  have h (x y : Point) : cyc (x+y) i=cyc x i+cyc y i := by
    rw [cyc,PathForce.edge_add,map_add];rfl
  simp only [applyAll,tri,h,out]

theorem dual (m : Data) (v : Point) (g : ℝ) (a : tri X=0) (Z : Edge → V ℝ) :
    probe m X (applyAll m v g Z)=
      tri fun i=>mass m i*ExitColumn.wt v g i*(X i ⋆₃ Z i) := by
  simp only [applyAll,tri,map_add,read m v g a]

lemma undo (m : Data) (v : Point) (g : ℝ) (Z : Edge → V ℝ) :
    applyAll m v g (fun i=>direct i (Z i))=tri fun i=>act m v g i (Z i) := by
  simp only [applyAll,tri,send,LinearMap.comp_apply,direct_twice]

end
end Three.ExitCycle
