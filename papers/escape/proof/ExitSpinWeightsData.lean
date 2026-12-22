import ExitSpinPlaneFinal

/-! The symmetric pair weights in the energy of the impulse. -/
namespace Three.ExitSpinWeights
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def kernel (m : Data) (v : Point) (g : ℝ) (i j : Edge) :=
  -(ExitCycle.mass m i*ExitCycle.coeff m i j)*ExitColumn.wt v g i*ExitColumn.wt v g j

def pref (m : Data) (v : Point) (g : ℝ) (i j : Edge) :=
  if i=j then kernel m v g i j/2 else kernel m v g i j

def chart (m : Data) (v : Point) (g : ℝ) : Diagram where
  pos := center v (offset m v 1)
  h := alt m v
  dot := ExitSpinPlane.dot v
  area := ExitSpinPlane.area v
  wt i j := pref m v g i j/(alt m v i*alt m v j)

lemma symm (m : Data) (v : Point) (g : ℝ) (i j : Edge) :
    kernel m v g i j=kernel m v g j i := by
  rw [kernel,kernel,weight_symm m i j]
  ring

lemma off (m : Data) (v : Point) (g : ℝ) (d : i≠j) :
    (chart m v g).wt i j =
      (m.m₁*m.m₂*m.m₃)*ExitColumn.wt v g i*ExitColumn.wt v g j/(alt m v i*alt m v j) := by
  simp only [chart,pref,ite_eq_right d,kernel,ExitCycle.weight m d,neg_neg]

lemma nonzero (p : Scalene v) (m : Data) (a : g≠0) (d : i≠j) :
    (chart m v g).wt i j≠0 := by
  rw [off m v g d]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero m.h₁.ne' m.h₂.ne') m.h₃.ne') (weight_ne p a i))
    (weight_ne p a j)) (mul_ne_zero (live p m i) (live p m j))

end
end Three.ExitSpinWeights
