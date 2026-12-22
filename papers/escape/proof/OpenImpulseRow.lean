import OpenImpulseRay

/-! The outgoing primitive uses only algebraic operations on the physical distances. -/
namespace Three.OpenImpulse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


variable {ι : Type} {Q : Input ι Point}

lemma data (a : Row Q) (v : Point) (i : Edge) :
    Row (fun s t w => piece v (Q s t w) i) := by
  have r : Term (fun s t w => size v (Q s t w) i) :=
    (a.length i).div (Term.const _)
  have c : Term (fun s t w => center v (Q s t w) i) :=
    ((Row.fixed (edgeAt v i)).dot (a.edge i)).div (Term.const _)
  have b := (a.edge i).sub ((Row.fixed (edgeAt v i)).scale c)
  exact ((Row.fixed (edgeAt v i)).scale r.inv).add (b.scale (r.mul (r.add c)).inv)

theorem measurable (m : Data) (v : Point) (g : ℝ) : SampleWindow.measurable (U m v g) := by
  intro ι Q a
  have h (i : Edge) : Row (fun s t w => act m v g i (piece v (Q s t w) i)) :=
    fun j => (Term.const (ExitColumn.wt v g i * PathForce.coeff m i j)).mul
      (data a v i (PathForce.axis j))
  exact ((h .x).add (h .y)).add (h .z)

end
end Three.OpenImpulse
