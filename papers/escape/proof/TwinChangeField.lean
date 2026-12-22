import TwinChangeCorrection

/-! Strict differentiation on the full forward domain, even for a radial pair. -/
namespace Three.TwinChange
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily ExitExchange ExitParameters
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} 


theorem strict (p : Apart v) (k : Ahead v x) (m : Data) (g : ℝ) (y : Point) :
    HasStrictFDerivAt (OpenRegular.field m v g)
      (fderiv ℝ (OpenRegular.field m v g) (x,y)) (x,y) := by
  have a : AnalyticAt ℝ (fun z : State => fderiv ℝ (U m v g) z.1) (x,y) :=
    (OpenRegular.smooth p k m g).fderiv.comp analyticAt_fst
  have d : AnalyticAt ℝ (fun z : State => z.2) (x,y) := analyticAt_snd
  have u := (a.hasStrictFDerivAt.clm_apply d.hasStrictFDerivAt).neg
  have j := u.congr_of_eventuallyEq (f₁:=OpenRegular.field m v g) (by
    filter_upwards [continuousAt_fst.eventually (OpenRegular.stable k)] with z l
    exact congrArg Neg.neg (OpenRegular.derivative p l m g z.2))
  exact j.congr_fderiv j.hasFDerivAt.fderiv.symm

def slope (m : Data) (g : ℝ) (v b q : Point) (s : ℝ) :=
  fderiv ℝ (OpenRegular.field m v g) (TwinState.base m v q g s) (TwinState.variation m v q b g s)

def rhs (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  t⁻¹ • (OpenResponse.integrand m g v b q h t s - OpenResponse.integrand m g v 0 q h t s)

set_option maxHeartbeats 650000 in
theorem joint (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point)
    (e : 1<s) (w : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun z : ℝ × ℝ => rhs m g v b q h z.1 z.2) (around s)
      (𝓝 (slope m g v b q s)) := by
  have a : Tendsto Prod.fst (around s) towards := tendsto_fst
  have d : Tendsto Prod.snd (around s) (𝓝 s) := tendsto_snd
  have dr : HasStrictFDerivAt (OpenRegular.field m v g)
      (fderiv ℝ (OpenRegular.field m v g) (TwinState.base m v q g s))
      (TwinState.base m v q g s) :=
    strict p w m g (U m v g (ExitLine.line s v q))
  have mov := ExitDifferential.moving (t₀:=fun z : ℝ × ℝ => z.1⁻¹)
    dr
    (TwinState.limit c g b a d e w) (TwinState.limit c g 0 a d e w)
    (TwinState.joint c p g b a d e w)
  simp only [rhs,OpenResponse.field_eq,slope]
  exact mov

end
end Three.TwinChange
