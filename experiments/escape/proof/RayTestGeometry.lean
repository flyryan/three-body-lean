import RayMassFinal

/-! Ordered collinear velocities with a noncentral parallel reference displacement. -/
namespace Three.RayTest
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} 

structure Ordered (v : Point) (e : V ℝ) (x y : ℝ) : Prop where
  unit : e ⋆₃ e = 1
  left : 0<x
  right : 0<y
  first : edgeAt v .x=x • e
  second : edgeAt v .y=y • e

lemma Ordered.third (r : Ordered v e x y) : edgeAt v .z=(x+y) • e := by
  rw [at_z,r.first,r.second,add_smul]

lemma Ordered.edge (r : Ordered v e x y) (j : Edge) :
    edgeAt v j=(gaps x y j) • e := by
  cases j
  · exact r.first
  · exact r.second
  · exact r.third

lemma Ordered.gap (r : Ordered v e x y) (j : Edge) :
    0<gaps x y j := by
  cases j
  · exact r.left
  · exact r.right
  · exact add_pos r.left r.right

lemma Ordered.length (r : Ordered v e x y) (i : Edge) :
    RealPhase.dist v i=gaps x y i :=
  (show Site e (gaps x y i) 1 v v i from
    ⟨r.unit,r.gap i,one_pos,r.edge i,(one_smul _ _).symm⟩).length

lemma Ordered.apart (r : Ordered v e x y) : Apart v :=
  fun i=>(r.length i).trans_ne (r.gap i).ne'

structure FrameData (v q : Point) (e : V ℝ) (x y a u c : ℝ) : Prop extends Ordered v e x y where
  clock : PoleTriangle.Clock a u c x y
  off : ∀ j, edgeAt q j = cols a u c j • edgeAt v j

end
end Three.RayTest
