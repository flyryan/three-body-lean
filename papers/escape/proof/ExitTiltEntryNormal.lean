import ExitTiltEntryDirected

/-! The normal interaction produces a single mixed product after adding the reverse edge. -/
namespace Three.ExitTiltEntry
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma normal_sum (a b u w X Y Z T : ℝ) (h : a≠0) (k : b≠0) :
    a*b*(u/a^2*(w/b^2)*(X*Y)+w/b^2*(u/a^2)*(Z*T))=
    (Y*X+T*Z)/(a*b)*u*w := by
  field_simp

lemma mixed (p : Scalene v) (a : ExitTiltLine.Frame m v q) (A B : Edge → ℝ) (i j : Edge) :
    alt m v i*alt m v j*
        (ExitSlope.factor v i q*ExitSlope.factor v j q*(B i*A j)+
         ExitSlope.factor v j q*ExitSlope.factor v i q*(B j*A i))=
      ExitTiltTests.mix A B i j/(alt m v i*alt m v j)*basis v q i 1*basis v q j 1 := by
  rw [ExitTiltLine.factor a,ExitTiltLine.factor a,tilt_one,tilt_one,ExitTiltTests.mix,add_comm (A i*B j)]
  exact normal_sum _ _ _ _ _ _ _ _ (live p m i) (live p m j)

end
end Three.ExitTiltEntry
