import ExitCycleFinal

/-! A fixed rotation by a positive right angle in the velocity plane. -/
namespace Three.ExitSpinPlane
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def axis (v : Point) := SpanSpace.direction (pole v)

def J (v : Point) (i : Edge) := axis v ×₃ cyc v i

def dot (v : Point) (i j : Edge) := cyc v i ⋆₃ cyc v j

def area (v : Point) (i j : Edge) := J v i ⋆₃ cyc v j

lemma unit (p : Scalene v) : axis v ⋆₃ axis v=1:=SpanSpace.unit p.open_area

lemma flat (v : Point) (i : Edge) : cyc v i ⋆₃ axis v=0 := by
  rw [cyc,direct_apply,axis,SpanSpace.direction,mul_dot,dot_mul,dot_pole,mul_zero,mul_zero]

lemma ortho (v : Point) (i : Edge) : cyc v i ⋆₃ J v i=0 := by
  rw [dot_comm,J,cross_dot_r]

lemma side (v : Point) (i j : Edge) : cyc v i ⋆₃ J v j= -area v i j := by
  rw [J,dot_cycle,cross_flip,←neg_one_smul ℝ,mul_dot,neg_one_mul]
  rfl

lemma square (v : Point) (i : Edge) : dot v i i=speed v i := ExitCycle.norm _ _

lemma anti (v : Point) (i j : Edge) : area v j i= -area v i j := by
  rw [area,dot_comm,side]

lemma back (p : Scalene v) (i : Edge) : J v i ×₃ axis v=cyc v i := by
  rw [J,cross_double,unit p,dot_comm (axis v) (cyc v i),flat,one_smul,zero_smul,sub_zero]

lemma turned (p : Scalene v) (i j : Edge) : J v i ⋆₃ J v j=dot v i j := by
  change J v i ⋆₃ (axis v ×₃ cyc v j)=_
  rw [dot_cycle,back p];rfl

lemma height (p : Scalene v) (i : Edge) : J v i ⋆₃ J v i=speed v i :=
  (turned p i i).trans (square v i)

lemma split (p : Scalene v) (i : Edge) (a : axis v ⋆₃ x=0) :
    speed v i • x=(cyc v i ⋆₃ x) • cyc v i+(J v i ⋆₃ x) • J v i := by
  have y:=spatial_basis (axis v) (cyc v i) (J v i) x
  change (J v i ⋆₃ J v i) • x=_ at y
  rw [a,zero_smul,zero_add,back p,height p] at y
  exact y

lemma det (p : Scalene v) (i j : Edge) :
    speed v i*speed v j=dot v i j^2+area v i j^2 := by
  have t:=congrArg (fun u : V ℝ=>u ⋆₃ cyc v j) (split p i
    (show axis v ⋆₃ cyc v j=0 by rw [dot_comm,flat]))
  simp only [add_dot,mul_dot,ExitCycle.norm] at t
  exact t.trans (by simp only [dot,area,pow_two])

end
end Three.ExitSpinPlane
