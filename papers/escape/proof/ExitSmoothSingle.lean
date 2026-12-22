import ExitExchangeFinal

/-! Analyticity on the open chart where the impact has nonzero length. -/
namespace Three.ExitSmooth
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v q y : Point} {m : Data} {g : ℝ} {i : Edge}


lemma center_an (v q : Point) (i : Edge) :
    AnalyticAt ℝ (fun z=>center v z i) q :=
  (ExitKernel.moment v i).toContinuousLinearMap.analyticAt q

lemma size_an (p : Scalene v) (a : Apart q) (i : Edge) :
    AnalyticAt ℝ (fun z=>size v z i) q :=
  (TailPair.dist_an (u:=fun z=>z) analyticAt_id a i).div analyticAt_const (p.apart i)

lemma lift_an (p : Scalene v) (a : Apart q) (i : Edge) :
    AnalyticAt ℝ (fun z=>liftSq v z i) q := by
  have u:=((size_an p a i).pow 2).sub ((center_an v q i).pow 2)
  apply u.congr
  exact Eventually.of_forall fun z=>by
    change size v z i ^ 2-center v z i ^ 2=liftSq v z i
    rw [ExitAngle.size_sq,add_sub_cancel_left]

lemma stable (p : Scalene v) (e : ExitImpulse.regular v q) :
    ∀ᶠ z in 𝓝 q, ExitImpulse.regular v z := by
  change ∀ᶠ z in 𝓝 q, ∀ i,0<liftSq v z i
  have b (i:Edge) : ∀ᶠ z in 𝓝 q,0<liftSq v z i :=
    (lift_an p e.apart i).continuousAt.eventually (lt_mem_nhds (e i))
  filter_upwards [b .x,b .y,b .z] with z x y w
  intro i
  cases i <;> assumption

lemma piece_an (p : Scalene v) (e : ExitImpulse.regular v q) (i : Edge) :
    AnalyticAt ℝ (fun z=>piece v z i) q := by
  have n:=ExitAngle.size_ne p e.apart i
  have u:=size_an p e.apart i
  have d : AnalyticAt ℝ (fun z=>tilt v z i) q :=
    analyticAt_const.sub ((center_an v q i).div u n)
  have a : AnalyticAt ℝ (fun z=>beta v z i) q :=
    ((lift_an p e.apart i).inv (e i).ne').smul ((impact v i).toContinuousLinearMap.analyticAt _)
  exact ((u.inv n).smul analyticAt_const).add (d.smul a)

end
end Three.ExitSmooth
