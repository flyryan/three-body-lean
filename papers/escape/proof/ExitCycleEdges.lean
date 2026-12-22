import ExitAugmentFinal

/-! Orienting the relative vectors along the cycle 12, 23, 31. -/
namespace Three.ExitCycle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def orient : Edge → ℝ
  | .x => 1
  | .y => 1
  | .z => -1

lemma twice (i : Edge) : orient i*orient i=1 := by cases i <;> norm_num [orient]

def direct (i : Edge) : V ℝ →ₗ[ℝ] V ℝ := orient i • LinearMap.id

lemma direct_apply (i : Edge) (x : V ℝ) : direct i x=orient i • x:=rfl

lemma direct_twice (i : Edge) (x : V ℝ) : direct i (direct i x)=x := by
  rw [direct_apply,direct_apply,smul_smul,twice,one_smul]

lemma same_dot (i : Edge) (x y : V ℝ) : direct i x ⋆₃ direct i y=x ⋆₃ y := by
  rw [direct_apply,direct_apply,mul_dot,dot_mul,←mul_assoc,twice,one_mul]

def cyc (v : Point) (i : Edge) := direct i (edgeAt v i)

lemma norm (v : Point) (i : Edge) : cyc v i ⋆₃ cyc v i=speed v i:=same_dot _ _ _

lemma rot (X : Edge→V ℝ) (a : tri X=0) : X .z= -(X .x+X .y) := by
  unfold tri at a
  exact eq_neg_of_add_eq_zero_right a

lemma closed (v : Point) : tri (cyc v)=0 := by
  simp only [tri,cyc,direct_apply,orient,at_z,one_smul,neg_smul]
  abel

lemma tri_order {A : Type} [AddCommGroup A] (X : Edge → A)
    (a : e≠l) (b : f≠l) (c : f≠e) : tri X=X e+X f+X l := by
  cases e <;> cases f <;> cases l <;> first | contradiction | unfold tri;abel

lemma sum_cyc (v : Point) (a : e≠l) (b : f≠l) (c : f≠e) :
    cyc v e+cyc v f+cyc v l=0 :=
  (tri_order _ a b c).symm.trans (closed v)

end
end Three.ExitCycle
