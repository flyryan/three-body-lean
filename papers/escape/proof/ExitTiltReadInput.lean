import ExitTiltEntryFinal

/-! Evaluation of the four letters on the actual translated velocity line. -/
namespace Three.ExitTiltRead
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum ExitTiltEntry
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def atTime (v q : Point) (s : ℝ) : Expr →+* ℝ :=
  ExitAlphabet.run ExitAlong.idR s (radius v q s) (center v q)

lemma input_eq (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    ExitPolar.slots (input ExitAlong.idR s (radius v q s) (center v q)) i =
      ExitTiltEntry.basis v (ExitLine.line s v q) i := by
  rw [ExitPolar.from_input,ExitTiltEntry.basis,free_center p]
  rfl

lemma eval (p : Scalene v) (m : Data) (g s : ℝ) (A B T : Edge → ℝ) (i j : Edge) :
    let q:=offset m v 1
    let w:=ExitLine.line s v q
    atTime v q s ((ExitSpinWeights.chart m v g).entry (ExitTiltTests.table v A B T) i j)=
      pref m v g i j*(ExitTiltSum.entry m v w A B T i j+ExitTiltSum.entry m v w A B T j i) := by
  dsimp only
  rw [atTime,Diagram.entry,map_mul,run_C,ExitPolar.run_form,input_eq p,input_eq p]
  simp only [ExitSpinWeights.chart,ExitTiltTests.table,ExitAlong.idR,RingHom.id_apply]
  rw [←ExitTiltEntry.symmetric p (line_frame p m s),←mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (live p m i) (live p m j))]

end
end Three.ExitTiltRead
