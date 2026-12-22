import ExitSpinWeightsFinal

/-! Two scalar readings of closure when the two centers agree. -/
namespace Three.ExitContacts
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {P : Diagram}


lemma closure (p : Scalene v) (m : Data) (g : ℝ) (a : e≠l) (b : f≠l) (c : f≠e)
    (u : center v (offset m v 1) e=center v (offset m v 1) f) :
    (chart m v g).step e l*speed v l+(alt m v e-alt m v f)*ExitSpinPlane.area v e l=0 ∧
    alt m v e*ExitSpinPlane.dot v e l+alt m v f*ExitSpinPlane.dot v f l+
      alt m v l*speed v l=0 := by
  have r:=alt_sum p m a b c
  dsimp only at r
  have j:=congrArg (fun x : V ℝ=>x ⋆₃ cyc v l) r
  have k:=congrArg (fun x : V ℝ=>x ⋆₃ J v l) r
  obtain ⟨h,y⟩:=gram v a b c
  have jl : J v l ⋆₃ cyc v l=0:=cross_dot_r _ _
  have al : ExitSpinPlane.area v l l=0:=jl
  simp only [add_dot,mul_dot,zero_dot,u,ExitSpinPlane.side,ExitSpinPlane.height p,turned p,
    ExitCycle.norm,jl,al,mul_zero,neg_zero,add_zero] at j k
  simp only [ExitSpinPlane.area,ExitSpinPlane.dot] at h y j k
  simp only [ExitSpinPlane.area,ExitSpinPlane.dot]
  constructor
  · change (center v (offset m v 1) l-center v (offset m v 1) e)*speed v l+_=0
    rw [u]
    linear_combination j-center v (offset m v 1) f*h-alt m v f*y
  linear_combination k+center v (offset m v 1) f*y

end
end Three.ExitContacts
