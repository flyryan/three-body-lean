import NormalPullFinal

/-! Differentiability of the scalar term multiplying a normal displacement. -/
namespace Three.NormalDiff
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

lemma smooth (w : Window v) (a : Ahead v x) (i : Edge) :
    AnalyticAt ℝ (fun y=>OpenImpulse.factor v y i) x := by
  have d : AnalyticAt ℝ (fun y=>size v y i) x :=
    (TailPair.dist_an (u:=fun z=>z) analyticAt_id a.apart i).div analyticAt_const (w.apart i)
  exact (d.mul (d.add (ExitSmooth.center_an v x i))).inv (a.ne w.apart i)

lemma derivative (w : Window v) (a : Ahead v x) (i : Edge) (y : Point) :
    fderiv ℝ (fun q=>OpenImpulse.factor v q i) x y=rateB v x i y := by
  let f := fun t : ℝ => x+t • y
  have r : HasDerivAt f y 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have n : f 0=x := by simp [f]
  have u : Ahead v (f 0) := by rwa [n]
  have j := (smooth w u i).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 r
  have b := j.unique (OpenImpulse.factor_rate w.apart u r i)
  rwa [n] at b

def response (m : Data) (v : Point) (g : ℝ) (i : Edge) (x : Point) :=
  rateB v x i (OpenImpulse.U m v g x)

lemma regular (w : Window v) (a : Ahead v x) (m : Data) (g : ℝ) (i : Edge) :
    DifferentiableAt ℝ (response m v g i) x := by
  have j:=(smooth w a i).fderiv.hasStrictFDerivAt.clm_apply
    (OpenRegular.smooth w.apart a m g).hasStrictFDerivAt
  have h:=j.congr_of_eventuallyEq (f₁:=response m v g i) (by
    filter_upwards [OpenRegular.stable a] with y b
    exact derivative w b i (OpenImpulse.U m v g y))
  exact h.hasFDerivAt.differentiableAt
end
end Three.NormalDiff
