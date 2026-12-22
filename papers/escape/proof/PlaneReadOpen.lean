import PlaneReadPlace

/-! There is a nonempty open set of feasible readings on every compatible planar level. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


def firstEdge (A : Axes n) (w : Coord) := Frame.lin A (w 0) (w 1)
def secondEdge (A : Axes n) (w : Coord) := Frame.lin A (w 2) (w 3)
def ready (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (w : Coord) :=
  Accept m h ℓ (firstEdge A w) (secondEdge A w) (w 4) (w 5)

theorem room (m : Data) (h : ℝ) (a : compatible n ℓ) (A : Axes n) :
    ∃ z, {w | ready m h ℓ A w} ∈ 𝓝 z := by
  obtain ⟨t,k⟩ := feasible m h a A
  let z : Coord := ![t*(A.i ⋆₃ A.i),0,0,A.j ⋆₃ A.j,0,0]
  have xx : firstEdge A z = t • A.i := by simp [firstEdge,z,Frame.lin,(norm_positive A.hi).ne']
  have yy : secondEdge A z = A.j := by simp [secondEdge,z,Frame.lin,(norm_positive A.hj).ne']
  have g : ready m h ℓ A z := by rw [ready,xx,yy];exact k
  exact ⟨z,nearby (lin_cont A z 0 1) (lin_cont A z 2 3)
    (continuous_apply 4).continuousAt (continuous_apply 5).continuousAt g⟩

theorem raised (a : compatible n ℓ) {A : Axes n} {w : Coord}
    (b : At m h ℓ (firstEdge A w) (secondEdge A w) (w 4) (w 5) r) : lift m h ℓ A w r := by
  refine ⟨place a b (lin_l A _ _) (lin_l A _ _),b.area,b.radial,?_⟩
  funext i
  fin_cases i
  · change observe (relative r) (Frame.dot A.i Xcol) = w 0
    rw [read_dot b.shell.1,b.rx];exact lin_i A _ _
  · change observe (relative r) (Frame.dot A.j Xcol) = w 1
    rw [read_dot b.shell.1,b.rx];exact lin_j A _ _
  · change observe (relative r) (Frame.dot A.i Ycol) = w 2
    rw [read_dot b.shell.1,b.ry];exact lin_i A _ _
  · change observe (relative r) (Frame.dot A.j Ycol) = w 3
    rw [read_dot b.shell.1,b.ry];exact lin_j A _ _
  · exact b.ra
  exact b.rb

theorem realized (a : compatible n ℓ) {A : Axes n} {w : Coord} (u : ready m h ℓ A w) :
    ∃ r, lift m h ℓ A w r := by
  obtain ⟨r,j⟩ := Accept.lift u
  exact ⟨r,raised a j⟩

end
end Three.PlaneRead
