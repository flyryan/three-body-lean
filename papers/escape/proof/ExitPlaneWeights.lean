import ExitPlaneVolume

/-! The projected numerator of each force in the moving length plane. -/
namespace Three.ExitPlane
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve 
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


def slope (v q : Point) (j : Edge) := 2*cov v q j

def offset (m : Data) (v : Point) (δ : ℝ) := δ • PathForce.A m v

def weightGap (v : Point) : Edge→ℝ
  | .x => invCube v .y - invCube v .z
  | .y => invCube v .z - invCube v .x
  | .z => invCube v .x - invCube v .y

def link (m : Data) (v : Point) (δ : ℝ) (i : Edge) :=
  vol (speed v) (slope v (offset m v δ)) (col m v v i)

lemma transfer (m : Data) (v : Point) (δ : ℝ) (i : Edge) :
    (m.m₁+m.m₂+m.m₃)*link m v δ i=2*δ*weightGap v i*det m v := by
  have h (j) : slope v (offset m v δ) j = 2*δ*(invCube v .x*col m v v .x j+
      invCube v .y*col m v v .y j + invCube v .z*col m v v .z j) := by
    rw [slope,offset,←split,cov,PathForce.edge_smul,dot_mul,cov]
    ring
  let M:=m.m₁+m.m₂+m.m₃
  have u : M*link m v δ i =
      vol (fun j => -(col m v v .x j+col m v v .y j+col m v v .z j))
      (slope v (offset m v δ)) (col m v v i) := by
    simp only [link,vol,weigh,blade,row,M]
    ring
  rw [u]
  cases i <;> simp only [det,vol,weigh,blade,h,weightGap] <;> ring

lemma Scalene.nonzero (p : Scalene v) (m : Data) (d : δ≠0) (i : Edge) :
    link m v δ i ≠ 0 := by
  have g : weightGap v i≠0 := by
    cases i <;> apply sub_ne_zero.mpr <;> apply p.different <;> decide
  intro h
  have y:=transfer m v δ i
  rw [h,mul_zero] at y
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero d) g) (p.nonsing m) y.symm

end
end Three.ExitPlane
