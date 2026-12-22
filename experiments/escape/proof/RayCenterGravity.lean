import RayTestFinal

/-! The two scalar accelerations of an ordered diagram. -/
namespace Three.RayCenter
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} {δ : ℝ}

def force (m : Data) (x y : ℝ) (i : Edge) :=
  tri fun j => -entries m i j / gaps x y j^2

def rate (m : Data) (x y : ℝ) (i : Edge) :=
  force m x y i / gaps x y i

def Irregular (m : Data) (x y : ℝ) : Prop :=
  rate m x y .y ≠ rate m x y .x

lemma accel (r : RayTest.Ordered v e x y) (m : Data) (i : Edge) :
    edgeAt (PathForce.A m v) i=force m x y i • e := by
  have j (l : Edge) : edgeAt (drive m v (-1) l) i=(-entries m i l/gaps x y l^2) • e := by
    rw [drive,ExitColumn.edge,ExitColumn.wt,invCube,r.length,r.edge,smul_smul,entries]
    congr 1
    have nz:=r.gap l
    field_simp
  have h:=total_drive m v (-1)
  rw [neg_neg,one_smul] at h
  rw [←h,force,tri,tri,PathForce.edge_add,PathForce.edge_add,j,j,j,add_smul,add_smul]

lemma scalar (r : RayTest.Ordered v e x y) (m : Data) (i : Edge) :
    edgeAt (PathForce.A m v) i = rate m x y i • edgeAt v i := by
  rw [accel r,r.edge,smul_smul,rate,div_mul_cancel₀ _ (r.gap i).ne']

lemma shifts (r : RayTest.Ordered v e x y) (m : Data) :
    (x+y)*rate m x y .z=x*rate m x y .x+y*rate m x y .y := by
  have h:=at_z (PathForce.A m v)
  rw [scalar r,scalar r,scalar r,r.third,r.first,r.second,smul_smul,
    smul_smul,smul_smul,←add_smul] at h
  have k:=congrArg (fun w=>e ⋆₃ w) h
  simp only [dot_mul,r.unit,mul_one] at k
  linear_combination k

end
end Three.RayCenter
