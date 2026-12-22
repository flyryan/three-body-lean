import ExitTiltReadInput

/-! A self-interaction is counted once. A mixed interaction uses both orders. -/
namespace Three.ExitTiltRead
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum ExitTiltEntry
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma nine (a : e≠l) (b : f≠l) (c : f≠e)
    (Q D : Edge → Edge → ℝ) (sym : ∀ i j,Q i j=Q j i)
    (E : Edge → Edge → ℝ)
    (h : ∀ i j,E i j=(if i=j then Q i j/2 else Q i j)*(D i j+D j i)) :
    E l l+E e e+E f f+(E e f+(E e l+E f l))=
      tri fun i=>tri fun j=>Q i j*D i j := by
  rw [tri_order _ a b c]
  simp only [h,ite_true,ite_eq_right a,ite_eq_right b,ite_eq_right c.symm,
    tri_order _ a b c]
  rw [sym f e,sym l e,sym l f]
  ring

end
end Three.ExitTiltRead
