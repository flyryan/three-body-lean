import OpenWaveList

/-! The second reading of the table is the projected force response. -/
namespace Three.OpenWave
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenRadial ExitAlphabet
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma local_DU (p : Apart v) (e : Ahead v q) (a : Shape v q) (m : Data) (g : ℝ)
    (Y : Point) :
    DU m v g q Y =
    tri (fun i => ExitImpulse.tilt v q i • (columns m v q g).d i Y +
      (size v q i)⁻¹^3 • (columns m v q g).e i Y +
      (center v q i * (size v q i)⁻¹^3) • (columns m v q g).f i Y) := by
  simp only [DU,tri,LinearMap.add_apply,LinearMap.comp_apply,OpenRadial.all p e a,
    OpenRadial.row,map_add,map_smul,columns]

theorem along_DU (p : Apart v) (e : Ahead v (ExitLine.line s v q)) (a : Shape v q)
    (m : Data) (g : ℝ) (Y : Point) :
    DU m v g (ExitLine.line s v q) Y =
    change (columns m v q g) (input ExitAlong.idR s (radius v q s) (center v q)) Y := by
  simp only [local_DU p e (a.shift p s),tilt p,translate p,OpenDirection.along p,
    change,input]
  rfl

theorem reading (p : Apart v) (a : Shape v (offset m v δ)) (g : ℝ) :
    ∀ᶠ s in atTop, OpenTest.response m v g δ s =
    run (RingHom.id ℝ) s (radius v (offset m v δ) s) (center v (offset m v δ))
      (second (columns m v (offset m v δ) g) (OpenReading.linear v)) := by
  filter_upwards [OpenHeights.ahead p (offset m v δ)] with s e
  change (OpenReading.linear v) (-(DU m v g (ExitLine.line s v (offset m v δ))
    (U m v g (ExitLine.line s v (offset m v δ))))) =
    run ExitAlong.idR s _ _ _
  rw [read_second,map_neg,along_DU p e a,along_U p e]
  rfl

end
end Three.OpenWave
