import ExitAugmentTest

/-! Match the five tests to the four mixed readings and the height. -/
namespace Three.ExitAugment
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitTable ExitIsolated ExitLink ExitTwoTests
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {e f l : Edge} {P : Diagram} {X Y : Test ℝ}


theorem install (p : Scalene v) (c : TailChart.Branch m v (offset m v 1) h)
    (l e : Edge) {u w : Expr} (a : Signal m g v b (offset m v 1) h u)
    (t : Signal m g v b (offset m v 1) h w) (j : ExitVerify.certificate
      (center v (offset m v 1)) (liftSq v (offset m v 1))
      (ExitExtra.append (top m g v (offset m v 1) l e) u w)) :
    ExitDefect.rank m g v b h := by
  obtain ⟨M,N,a⟩:=a
  obtain ⟨S,T,t⟩:=t
  refine ⟨![pick m v l,pick m v e,M,S],![0,0,N,T],
    ExitVerify.scalene p m one_ne_zero j ?_⟩
  have y:=(ExitResponse.track p one_ne_zero c g b).rates
    (ExitColumn.height v (offset m v 1)) (pick m v l) (pick m v e)
  rintro (_|i)
  · exact y 0
  fin_cases i
  · simpa [ExitBundle.readings,ExitBundle.bundle,Three.Radial.cons,ExitExtra.append,
      ExitPaired.normal,ExitView.triple,top] using y 1
  · simpa [ExitBundle.readings,ExitBundle.bundle,Three.Radial.cons,ExitExtra.append,
      ExitPaired.normal,ExitView.triple,top] using y 2
  · exact a
  · exact t

end
end Three.ExitAugment
