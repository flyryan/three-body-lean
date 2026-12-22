import OpenRadialFinal

/-! One modified column suffices for a radial third side. -/
namespace Three.OpenWave
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenRadial ExitAlphabet
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


def columns (m : Data) (v q : Point) (g : ℝ) : ListData where
  a := drive m v g
  b i := act m v g i (beta v q i)
  d i := (act m v g i).comp (bend v q i)
  e i := (act m v g i).comp (short v q i)
  f i := (act m v g i).comp (OpenRadial.last v q i)

lemma translate (p : Apart v) (m : Data) (q : Point) (g s : ℝ) :
    columns m v (ExitLine.line s v q) g = columns m v q g := by
  simp only [columns,OpenRadial.last,tall,short,bend,mirror,beta,
    OpenHeights.shift p,OpenHeights.shift_radial p,along_impact p]

lemma tilt (p : Apart v) (q : Point) (s : ℝ) (i : Edge) :
    ExitImpulse.tilt v (ExitLine.line s v q) i = 1-(s+center v q i)/radius v q s i := by
  rw [ExitImpulse.tilt,OpenDirection.along p]
  rfl

theorem along_U (p : Apart v) (e : Ahead v (ExitLine.line s v q)) (g : ℝ) (m : Data) :
    U m v g (ExitLine.line s v q) =
    impulse (columns m v q g) (radius v q) (center v q) s := by
  simp only [OpenImpulse.U,OpenTilt.piece_eq p e,ExitImpulse.piece,tilt p,beta,
    OpenHeights.shift p,along_impact p,map_add,map_smul,impulse,step,input,columns,drive]
  rfl

end
end Three.OpenWave
