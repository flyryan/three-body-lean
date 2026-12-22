import ExitTiltTestsInject

/-! Two fixed probes and the exact off-diagonal independence required by the residue test. -/
namespace Three.ExitTiltTests
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def left : Edge → ℝ
  | .x=>1
  | .y=>0
  | .z=> -1

def right : Edge → ℝ
  | .x=>0
  | .y=>1
  | .z=> -1

lemma ends : tri left=0 ∧ tri right=0 := by norm_num [tri,left,right]

theorem separate (v : Point) (T R : Edge → ℝ) (a : e≠l) (b : f≠l) (c : f≠e)
    (r : tri A=0) (n : A≠0) :
    ExitTwoTests.distinct (table v A left T) (table v A right R) l e f := by
  intro x y h
  let B : Edge → ℝ := fun i=>x*left i+y*right i
  have t : tri B=0 := by simp only [B,tri,left,right];ring
  have w (i j : Edge) :
      (join (RingHom.id ℝ) (table v A left T) (table v A right R) x y).Z i j=mix A B i j := by
    simp only [ExitTable.join,table,RingHom.id_apply,mix,B]
    ring
  rcases h with ⟨h₁,h₂,h₃⟩
  rw [w] at h₁ h₂ h₃
  have z:=inject n (full a b c r t h₁ h₂ h₃)
  exact ⟨by simpa [B,left,right] using congrFun z .x,
    by simpa [B,left,right] using congrFun z .y⟩

end
end Three.ExitTiltTests
