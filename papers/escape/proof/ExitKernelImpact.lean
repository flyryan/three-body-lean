import ExitColumnFinal

/-! Three relative readings of an arbitrary variation about the free line. -/
namespace Three.ExitKernel
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


abbrev VectorRead := Point →ₗ[ℝ] V ℝ

def component (i : Edge) : VectorRead where
  toFun Y := edgeAt Y i
  map_add' Y Z := PathForce.edge_add _ _ _
  map_smul' a Y := by rw [PathForce.edge_smul]; rfl

def moment (v : Point) (i : Edge) : Observe where
  toFun Y := center v Y i
  map_add' Y Z := by
    simp only [center,cov,PathForce.edge_add,dot_add,add_div]
  map_smul' a Y := by
    simp only [center,cov,PathForce.edge_smul,dot_mul,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

def impact (v : Point) (i : Edge) : VectorRead :=
  component i - (moment v i).smulRight (edgeAt v i)

lemma impact_apply (v Y : Point) (i : Edge) :
    impact v i Y = edgeAt Y i - center v Y i • edgeAt v i := rfl

lemma impact_normal (v Y : Point) (i : Edge) :
    impact v i Y = normal (edgeAt v i) (edgeAt Y i) := rfl

lemma perp (p : Scalene v) (q : Point) (i : Edge) :
    edgeAt v i ⋆₃ impact v i q = 0 := ImpulseGeometry.transverse (p.moves i) _

def radial (v q : Point) (i : Edge) : Observe where
  toFun Y := (impact v i q ⋆₃ edgeAt Y i)/speed v i
  map_add' Y Z := by simp only [PathForce.edge_add,dot_add,add_div]
  map_smul' a Y := by
    simp only [PathForce.edge_smul,dot_mul,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

lemma radial_apply (v q : Point) (i : Edge) (Y : Point) :
    radial v q i Y=(impact v i q ⋆₃ edgeAt Y i)/speed v i := rfl

end
end Three.ExitKernel
