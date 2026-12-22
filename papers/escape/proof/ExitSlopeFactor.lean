import ExitProjectedFinal

/-! Separate the normal factor of one edge and compute its derivative. -/
namespace Three.ExitSlope
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse ExitNormalField
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


def factor (v : Point) (i : Edge) (q : Point) : ℝ := tilt v q i/liftSq v q i

def slope (v : Point) (i : Edge) (q Y : Point) : ℝ :=
  fderiv ℝ (factor v i) q Y

lemma analytic (p : Scalene v) (e : ExitImpulse.regular v q) (i : Edge) :
    AnalyticAt ℝ (factor v i) q := by
  have k : AnalyticAt ℝ (fun z=>tilt v z i) q :=
    analyticAt_const.sub ((ExitSmooth.center_an v q i).div
      (ExitSmooth.size_an p e.apart i) (size_ne p e.apart i))
  exact k.div (ExitSmooth.lift_an p e.apart i) (e i).ne'

lemma slope_an (p : Scalene v) (e : ExitImpulse.regular v q) (i : Edge) (Y : Point) :
    DifferentiableAt ℝ (fun z : Point × Point=>slope v i z.1 z.2) (q,Y) := by
  have a : AnalyticAt ℝ (fun z:Point × Point=>fderiv ℝ (factor v i) z.1) (q,Y) :=
    (analytic p e i).fderiv.comp analyticAt_fst
  have b : AnalyticAt ℝ (fun z:Point × Point=>z.2) (q,Y) := analyticAt_snd
  exact (a.hasStrictFDerivAt.clm_apply b.hasStrictFDerivAt).hasFDerivAt.differentiableAt

lemma value (p : Scalene v) (e : ExitImpulse.regular v q) (i : Edge) (Y : Point) :
    slope v i q Y =
      (size v q i)⁻¹^3*(center v q i*radial v q i Y*(liftSq v q i)⁻¹-center v Y i)
      - 2 * radial v q i Y*tilt v q i*((liftSq v q i)⁻¹)^2 := by
  let f:=fun r:ℝ=>q+r • Y
  have k : HasDerivAt f Y 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add q
  have a : f 0=q := by simp [f]
  have w : ExitImpulse.regular v (f 0) := by rwa [a]
  have b := (analytic p w i).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 k
  have l := (tilt_rate p k w.apart i).div (lift_rate p k i) (w i).ne'
  have n := b.unique l
  rw [a] at n
  rw [slope,n]
  have z:liftSq v q i≠0:=(e i).ne'
  rw [div_eq_mul_inv,←inv_pow]
  ring_nf
  field_simp

end
end Three.ExitSlope
