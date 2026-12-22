import ExitAugmentCombine

/-! Reduction of the rank problem to identification of two real measurements. -/
namespace Three.ExitAugment
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitTable ExitIsolated ExitLink ExitTwoTests
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {e f l : Edge} {P : Diagram} {X Y : Test ℝ}


theorem sufficient (p : Scalene v) (n : g≠0) (c : TailChart.Branch m v (offset m v 1) h)
    (r : P.pos=center v (offset m v 1)) (s : P.heights=liftSq v (offset m v 1))
    (t : ThreeEdges P l e f) (u : Geometry P l e f)
    (xt : suitable P X l e f) (yt : suitable P Y l e f) (d : ExitTwoTests.distinct X Y l e f)
    (a : Signal m g v b (offset m v 1) h (P.read X l e f))
    (z : Signal m g v b (offset m v 1) h (P.read Y l e f)) :
    ExitDefect.rank m g v b h := by
  have j : ExitVerify.certificate P.pos P.heights
      (ExitExtra.append (top m g v (offset m v 1) l e) (P.read X l e f) (P.read Y l e f)) :=
    ExitTwoTests.certificate t u xt yt d (rows p m n t.le t.lf t.ef)
  rw [r,s] at j
  exact install p c l e a z j

end
end Three.ExitAugment
