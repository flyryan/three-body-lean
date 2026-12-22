import ExitResponseTrack

/-! Four algebraically independent readings for the limiting response. -/
namespace Three.ExitResponse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


theorem free (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (n : g≠0) (b : Point) :
    ∃ M N : Observe, ExitAlong.free (triple (ExitColumn.height v (offset m v δ)) M N
      (ExitFlight.change m g v b (TailChart.drive m 0 v (offset m v δ)))
      (C m g v b (offset m v δ) h)) :=
  ExitOff.independent p m d n (track p d c g b)

end
end Three.ExitResponse
