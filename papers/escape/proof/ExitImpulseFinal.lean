import ExitImpulseField

/-! The primitive and its full derivative agree with the free-line table. -/
namespace Three.ExitImpulse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma line_tilt (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    tilt v (ExitLine.line s v q) i = 1-(s+center v q i)/radius v q s i := by
  rw [tilt,free_center p]
  rfl

lemma along_U (p : Scalene v) (q : Point) (g s : ℝ) (m : Data) :
    U m v g (ExitLine.line s v q) =
    impulse (table m v q g) (radius v q) (center v q) s := by
  have u (i : Edge) : beta v (ExitLine.line s v q) i=beta v q i :=
    (ExitAngle.motion p q s i).2.2.2
  simp only [U,piece,u,line_tilt p,map_add,map_smul,impulse,step,input,table,drive]
  rfl

lemma along_DU (p : Scalene v) (q Y : Point) (g s : ℝ) (m : Data) :
    DU m v g (ExitLine.line s v q) Y =
      change (table m v q g) (input ExitAlong.idR s (radius v q s) (center v q)) Y := by
  simp only [DU,line_tilt p,constant_table p,free_center p,change,input,tri,LinearMap.add_apply,
    LinearMap.smul_apply]
  rfl

theorem along_C (p : Scalene v) (q : Point) (g s : ℝ) (m : Data) :
    -(DU m v g (ExitLine.line s v q) (U m v g (ExitLine.line s v q))) =
      response (table m v q g) (radius v q) (center v q) s := by
  rw [along_DU p,along_U p]
  rfl

end
end Three.ExitImpulse
