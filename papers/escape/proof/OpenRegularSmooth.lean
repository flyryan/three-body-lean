import OpenDirectionFinal

/-! The primitive is analytic over the open forward region. -/
namespace Three.OpenRegular
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


lemma stable (e : Ahead v q) : ∀ᶠ z in 𝓝 q, Ahead v z := by
  have b (i : Edge) : ∀ᶠ z in 𝓝 q, 0 < center v z i :=
    (ExitSmooth.center_an v q i).continuousAt.eventually (lt_mem_nhds (e i))
  filter_upwards [b .x,b .y,b .z] with z x y w
  intro i
  cases i <;> assumption

lemma piece_an (p : Apart v) (e : Ahead v q) (i : Edge) :
    AnalyticAt ℝ (fun z => piece v z i) q := by
  have a : AnalyticAt ℝ (fun z => size v z i) q :=
    (TailPair.dist_an (u:=fun z => z) analyticAt_id e.apart i).div analyticAt_const (p i)
  have b : AnalyticAt ℝ (fun z => factor v z i) q :=
    (a.mul (a.add (ExitSmooth.center_an v q i))).inv (e.ne p i)
  exact ((a.inv (e.pos p i).ne').smul analyticAt_const).add
    (b.smul ((impact v i).toContinuousLinearMap.analyticAt _))

theorem smooth (p : Apart v) (e : Ahead v q) (m : Data) (g : ℝ) :
    AnalyticAt ℝ (U m v g) q := by
  have h (i : Edge) : AnalyticAt ℝ (fun z => act m v g i (piece v z i)) q :=
    ((act m v g i).toContinuousLinearMap.analyticAt _).comp (piece_an p e i)
  exact ((h .x).add (h .y)).add (h .z)

theorem derivative (p : Apart v) (e : Ahead v q) (m : Data) (g : ℝ) (y : Point) :
    fderiv ℝ (U m v g) q y = DU m v g q y := by
  let f := fun t : ℝ => q+t • y
  have r : HasDerivAt f y 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add q
  have n : f 0=q := by simp [f]
  have u : Ahead v (f 0) := by rwa [n]
  have a := (smooth p u m g).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 r
  have w := a.unique (OpenImpulse.derivative p u r m g)
  rwa [n] at w

def field (m : Data) (v : Point) (g : ℝ) (Y : Point × Point) :=
  -(DU m v g Y.1 Y.2)

lemma continuous (p : Apart v) (e : Ahead v q) (m : Data) (g : ℝ) (y : Point) :
    ContinuousAt (field m v g) (q,y) := by
  have a : AnalyticAt ℝ (fun z : Point × Point => fderiv ℝ (U m v g) z.1) (q,y) :=
    (smooth p e m g).fderiv.comp analyticAt_fst
  have b : AnalyticAt ℝ (fun z : Point × Point => z.2) (q,y) := analyticAt_snd
  have j := (a.hasStrictFDerivAt.clm_apply b.hasStrictFDerivAt).neg
  exact (j.congr_of_eventuallyEq (f₁:=field m v g) (by
    filter_upwards [continuousAt_fst.eventually (stable e)] with z h
    exact congrArg Neg.neg (derivative p h m g z.2))).hasFDerivAt.continuousAt

end
end Three.OpenRegular
