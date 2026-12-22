import ExitSlopeFinal

/-! Only the derivative of the vanishing vector survives in each product. -/
namespace Three.ExitMix
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse ExitNormalField ExitSlope
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


lemma vanish {f : ℝ → ℝ} {u : ℝ → Point}
    (a : DifferentiableAt ℝ f s) (d : HasDerivAt u Y s)
    (z : ExitTransverse.cut v (u s)=0) (i : Edge) :
    HasDerivAt (fun t=>f t • edgeAt (ExitTransverse.cut v (u t)) i)
      (f s • edgeAt (ExitTransverse.cut v Y) i) s := by
  have k := a.hasDerivAt.smul (ExitAngle.read
    ((ExitTransverse.cut v).hasFDerivAt.comp_hasDerivAt s d) (component i))
  have y : (component i) (ExitTransverse.cut v (u s))=0 := by rw [z,map_zero]
  simp only [Function.comp_apply,y,smul_zero,add_zero] at k
  exact k

def term (v q Y : Point) (i : Edge) (B A : Point) : V ℝ :=
  factor v i q • edgeAt A i + slope v i q Y • edgeAt B i

lemma product {f : ℝ → Point × Point} {a : Point × Point}
    (d : HasDerivAt f a s) (p : Scalene v) (e : ExitImpulse.regular v (f s).1)
    (h₁ : ExitTransverse.cut v (f s).1=0) (h₂ : ExitTransverse.cut v (f s).2=0) (i : Edge) :
    HasDerivAt (fun t=>proj v (ExitImpulse.diff v (f t).1 i (f t).2))
      (term v (f s).1 (f s).2 i (ExitTransverse.cut v a.1) (ExitTransverse.cut v a.2)) s := by
  have d₁ : HasDerivAt (fun t=>(f t).1) a.1 s :=
    (ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt s d
  have d₂ : HasDerivAt (fun t=>(f t).2) a.2 s :=
    (ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt s d
  have j : DifferentiableAt ℝ (fun t=>factor v i (f t).1) s :=
    (ExitSlope.analytic p e i).differentiableAt.comp (f:=fun t=>(f t).1) s d₁.differentiableAt
  have k : DifferentiableAt ℝ (fun t=>slope v i (f t).1 (f t).2) s :=
    (slope_an p e i (f s).2).comp (f:=f) s d.differentiableAt
  apply ((vanish j d₂ h₂ i).fun_add (vanish k d₁ h₁ i)).congr_of_eventuallyEq
  filter_upwards [d₁.continuousAt.eventually (ExitSmooth.stable p e)] with t h
  exact ExitSlope.derivative p h i (f t).2

end
end Three.ExitMix
