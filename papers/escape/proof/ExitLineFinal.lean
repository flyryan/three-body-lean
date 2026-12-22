import ExitLineDistance

/-! Exact splitting of the physical field on the reference flight. -/
namespace Three.ExitLine
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve ExitPlane
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


def parallel (m : Data) (v w : Point) (k : ℝ) (j i : Edge) :=
  2*k*invCube v i*col m w v i j

def constantPart (m : Data) (v w q : Point) (k : ℝ) (j i : Edge) :=
  2*k*invCube v i*col m w q i j

def summand (m : Data) (v w q : Point) (k s : ℝ) (j i : Edge) :=
  ExitForce.term s (radius v q s i) (parallel m v w k j i) (constantPart m v w q k j i)

theorem sum (p : Scalene v) (m : Data) (d : δ≠0) (w : Point) (k s : ℝ) (j : Edge) :
    2*k*cov w (PathForce.A m (line s v (offset m v δ))) j =
      summand m v w (offset m v δ) k s j .x + summand m v w (offset m v δ) k s j .y +
        summand m v w (offset m v δ) k s j .z := by
  have h (i) : col m w (line s v (offset m v δ)) i j =
      col m w v i j*s+col m w (offset m v δ) i j := by
    rw [col,col,col,line,PathForce.edge_add,PathForce.edge_smul,dot_add,dot_mul]
    ring
  rw [ExitPlane.split]
  simp only [normalize p m d, h, summand, ExitForce.term,parallel,constantPart,div_eq_mul_inv]
  ring

theorem survives (p : Scalene v) (m : Data) (d : δ≠0) {k : ℝ} (a : k≠0) (i : Edge) :
    vol (speed v) (ExitPlane.slope v (offset m v δ))
      (fun j => parallel m v v k j i) ≠ 0 := by
  have b:=mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero : (2:ℝ)≠0) a)
    (p.cube i)) (p.nonzero m d i)
  convert b using 2
  simp only [vol,weigh,parallel,link]
  ring

end
end Three.ExitLine
