import OpenWaveFinal

/-! Isolate the product of the two independent signs. -/
namespace Three.OpenCross
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenRadial ExitAlphabet OpenWave
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


def mixed (p : ListData) (L : Observe) :=
  L (p.d .x (p.a .y)) + L (p.d .y (p.a .x))

lemma four (p : ListData) (L : Observe) :
    pulse (OpenMasks.signs 1 1) (second p L) -
    pulse (OpenMasks.signs 1 (-1)) (second p L) -
    pulse (OpenMasks.signs (-1) 1) (second p L) +
    pulse (OpenMasks.signs (-1) (-1)) (second p L) = 4 * mixed p L := by
  simp [ExitWave.two,tri,OpenMasks.signs,ExitFour.masks,mixed]
  ring

theorem vanishing {p : ListData} {L : Observe}
    (h : OpenMasks.vanishes (second p L)) : mixed p L = 0 := by
  have e := four p L
  have a : (1 : ℝ)^2=1 := by norm_num
  have b : (-1 : ℝ)^2=1 := by norm_num
  rw [h _ _ a a,h _ _ a b,h _ _ b a,h _ _ b b] at e
  linarith only [e]

end
end Three.OpenCross
