import ExitNormalFieldProjection

/-! Decay on approach to the fixed velocity at the positive end. -/
namespace Three.ExitNormalField
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


theorem decay (p : Scalene v) (m : Data) (q : Point) (g : ℝ) (Y : Point) :
    Tendsto (fun s=>field m v g (ExitLine.line s v q) Y) atTop (𝓝 0) := by
  have l (i : Edge) :
      Tendsto (fun s=>act m v g i (tilt v (ExitLine.line s v q) i •
        ((liftSq v (ExitLine.line s v q) i)⁻¹ • edgeAt Y i))) atTop (𝓝 0) := by
    have t := (ExitDecay.tilt_zero p q i).smul
      (tendsto_const_nhds (x:=(liftSq v q i)⁻¹ • edgeAt Y i))
    rw [zero_smul] at t
    simp_rw [free_lift p]
    simpa only [map_zero] using! ((act m v g i).continuous_of_finiteDimensional.tendsto 0).comp t
  simpa only [zero_add] using! ((l .x).add (l .y)).add (l .z)

end
end Three.ExitNormalField
