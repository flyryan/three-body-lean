import ExitColumnForce

/-! Take a scalar product on each edge and evaluate an alternating form. -/
namespace Three.ExitColumn
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


def project (v : Point) (i : Edge) : Observe where
  toFun Y:=cov v Y i
  map_add' x y:=by rw [cov,PathForce.edge_add,dot_add];rfl
  map_smul' s x:=by rw [cov,PathForce.edge_smul,dot_mul];rfl

def observe (v : Point) (a b : Edge → ℝ) : Observe where
  toFun Y:=vol a b (cov v Y)
  map_add' x y:=by simp only [vol,weigh,cov,PathForce.edge_add,dot_add];ring
  map_smul' s x:=by
    simp only [vol,weigh,cov,PathForce.edge_smul,dot_mul,RingHom.id_apply,smul_eq_mul]
    ring

def height (v q : Point) := observe v (speed v) (ExitPlane.slope v q)

lemma coeff (m : Data) (v : Point) (g : ℝ) (i j : Edge) :
    cov v (drive m v g i) j = -wt v g i*col m v v i j := by
  rw [cov,drive,edge,dot_mul,col]
  ring

lemma direction (m : Data) (v : Point) (g : ℝ) (i : Edge) (a b : Edge→ℝ) :
    observe v a b (drive m v g i) = -wt v g i*vol a b (col m v v i) := by
  change vol a b (cov v (drive m v g i))=_
  simp only [vol,weigh,coeff]
  ring

lemma visible (h : Scalene v) (m : Data) (u : δ≠0) (t : g≠0) (i : Edge) :
    height v (offset m v δ) (drive m v g i) ≠ 0 := by
  rw [height,direction]
  exact mul_ne_zero (neg_ne_zero.mpr (weight_ne h t i)) (h.nonzero m u i)

end
end Three.ExitColumn
