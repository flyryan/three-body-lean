import ExitViewFinal

/-! Pair forces with the inverse cube of the fixed velocity length. -/
namespace Three.ExitColumn
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


def wt (v : Point) (g : ℝ) (i : Edge) := g*invCube v i

def act (m : Data) (v : Point) (g : ℝ) (i : Edge) : V ℝ →ₗ[ℝ] Point where
  toFun x t:=wt v g i*PathForce.coeff m i t*x (PathForce.axis t)
  map_add' x y := by ext t;simp only [Pi.add_apply,mul_add]
  map_smul' s x := by ext t;simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul];ring

def drive (m : Data) (v : Point) (g : ℝ) (i : Edge) : Point :=
  act m v g i (edgeAt v i)

lemma edge (m : Data) (v : Point) (g : ℝ) (i j : Edge) (x : V ℝ) :
    edgeAt (act m v g i x) j = (-(wt v g i*coupling m j i)) • x := by
  funext t
  cases j <;> simp only [coupling,at_z,Pi.add_apply,at_x,at_y,act,LinearMap.coe_mk,
    AddHom.coe_mk,PathForce.coeff,PathForce.axis,Sum.elim_inl,Sum.elim_inr,id_eq,
    Pi.smul_apply,smul_eq_mul] <;> ring

lemma total_drive (m : Data) (v : Point) (g : ℝ) :
    tri (drive m v g) = (-g) • PathForce.A m v := by
  funext t
  simp only [tri,drive,act,LinearMap.coe_mk,AddHom.coe_mk,wt,invCube,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,PathForce.A,PathForce.component]
  ring

lemma coupling_ne (m : Data) (i j : Edge) : coupling m j i ≠0 := by
  have a:=m.h₁
  have b:=m.h₂
  have c:=m.h₃
  cases i <;> cases j <;> simp only [coupling,Data.leftMass,Data.rightMass] <;> linarith

lemma weight_ne (h : Scalene v) (t : g≠0) (i : Edge) : wt v g i≠0 :=
  mul_ne_zero t (h.cube i)

end
end Three.ExitColumn
