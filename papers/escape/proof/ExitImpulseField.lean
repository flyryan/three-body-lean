import ExitImpulseEdge

/-! Sum the three weighted edges in the six relative coordinates. -/
namespace Three.ExitImpulse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


def U (m : Data) (v : Point) (g : ℝ) (q : Point) : Point :=
  tri fun i=>act m v g i (piece v q i)

def DU (m : Data) (v : Point) (g : ℝ) (q : Point) : Push :=
  tri fun i=>tilt v q i • (table m v q g).d i + (size v q i)⁻¹^3 • (table m v q g).e i +
    (center v q i*(size v q i)⁻¹^3) • (table m v q g).f i

lemma value (m : Data) (v q : Point) (g : ℝ) (Y : Point) :
    DU m v g q Y = tri (fun i=>act m v g i (diff v q i Y)) := by
  simp only [DU,tri,diff,LinearMap.add_apply,LinearMap.smul_apply,table,
    LinearMap.comp_apply,map_add,map_smul]

def regular (v q : Point) := ∀ i,0<liftSq v q i

lemma regular.apart (h : regular v q) : Apart q :=
  fun i=>ExitAngle.clear (h i)

theorem derivative (p : Scalene v) (u : HasDerivAt X Y t)
    (e : regular v (X t)) (m : Data) (g : ℝ) :
    HasDerivAt (fun s=>U m v g (X s)) (DU m v g (X t) Y) t := by
  rw [value]
  have r (i : Edge) := vector (edge_rate p u e.apart (e i).ne') (act m v g i)
  exact ((r .x).fun_add (r .y)).fun_add (r .z)

end
end Three.ExitImpulse
