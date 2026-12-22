import OpenImpulseDifferential

/-! The derivative is linear in the displacement on the whole outgoing region. -/
namespace Three.OpenImpulse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


def diff (v q : Point) (i : Edge) : VectorRead :=
  ((-(size v q i)⁻¹^2) • rateR v q i).smulRight (edgeAt v i) +
    (factor v q i • impact v i + (rateB v q i).smulRight (impact v i q))

def DU (m : Data) (v : Point) (g : ℝ) (q : Point) : Push :=
  tri fun i => (act m v g i).comp (diff v q i)

lemma edge_rate (p : Apart v) (e : Ahead v (X t)) (u : HasDerivAt X Y t) (i : Edge) :
    HasDerivAt (fun s => piece v (X s) i) (diff v (X t) i Y) t := by
  have r : HasDerivAt (fun s => (size v (X s) i)⁻¹)
      ((-(size v (X t) i)⁻¹^2) * rateR v (X t) i Y) t := by
    convert! (size_rate p e u i).inv (e.pos p i).ne' using 1
    rw [inv_pow]
    ring
  exact (r.smul_const _).add ((factor_rate p e u i).smul (impact_rate u v i))

theorem derivative (p : Apart v) (e : Ahead v (X t)) (u : HasDerivAt X Y t)
    (m : Data) (g : ℝ) :
    HasDerivAt (fun s => U m v g (X s)) (DU m v g (X t) Y) t := by
  have r (i : Edge) := vector (edge_rate p e u i) (act m v g i)
  exact ((r .x).fun_add (r .y)).fun_add (r .z)

end
end Three.OpenImpulse
