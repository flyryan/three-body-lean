import ExitTiltTestsTable

/-! Closure controls all three mixed entries including at repeated clocks. -/
namespace Three.ExitTiltTests
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma row (a : e≠l) (b : f≠l) (c : f≠e) (r : tri A=0) (t : tri B=0) :
    mix A B e f+mix A B e l= -2*(A e*B e) := by
  rw [tri_order A a b c] at r
  rw [tri_order B a b c] at t
  simp only [mix]
  linear_combination B e*r+A e*t

theorem usable (p : Scalene v) (m : Data) (g : ℝ) (T : Edge → ℝ)
    (a : e≠l) (b : f≠l) (c : f≠e) (r : tri A=0) (t : tri B=0) :
    ExitTwoTests.suitable (chart m v g) (table v A B T) l e f := by
  refine ⟨reference p m g A B T,?_⟩
  constructor <;> simp only [table,ExitSpinWeights.chart,RingHom.id_apply,ExitSpinPlane.square,
    mul_assoc,normalized p]
  · exact row a b c r t
  · rw [comm A B e f]
    exact row b a c.symm r t
  rw [comm A B e l,comm A B f l]
  exact row b.symm c.symm a r t

end
end Three.ExitTiltTests
