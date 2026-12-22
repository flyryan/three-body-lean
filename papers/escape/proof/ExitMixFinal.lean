import ExitMixProduct

/-! Compute the normal projection of the directional derivative of the remainder field. -/
namespace Three.ExitMix
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse ExitNormalField ExitSlope
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


def mix (m : Data) (v : Point) (g : ℝ) (q Y B A : Point) :=
  -(tri fun i=>act m v g i (term v q Y i B A))

theorem projection (p : Scalene v) (e : ExitImpulse.regular v q)
    (h₁ : ExitTransverse.cut v q=0) (h₂ : ExitTransverse.cut v Y=0)
    (m : Data) (g : ℝ) (a : Point × Point) :
    ExitTransverse.cut v (fderiv ℝ (ExitSmooth.field m v g) (q,Y) a)=
      mix m v g q Y (ExitTransverse.cut v a.1) (ExitTransverse.cut v a.2) := by
  let f:=fun t:ℝ=>(q,Y)+t • a
  have d : HasDerivAt f a 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add (q,Y)
  have w : f 0=(q,Y) := by simp [f]
  have e' : ExitImpulse.regular v (f 0).1 := by rwa [w]
  have l (i : Edge) := ExitAngle.vector
    (product d p e' (by rw [w];exact h₁) (by rw [w];exact h₂) i) (act m v g i)
  have k : HasDerivAt (fun t=>ExitTransverse.cut v (ExitSmooth.field m v g (f t)))
      (mix m v g q Y (ExitTransverse.cut v a.1) (ExitTransverse.cut v a.2)) 0 := by
    have t := (((l .x).fun_add (l .y)).fun_add (l .z)).neg
    rw [w] at t
    simp only [ExitSmooth.field,ExitImpulse.value,tri,map_neg,map_add,column]
    exact t
  have r := (ExitSmooth.strict p e' m g (f 0).2).hasFDerivAt.comp_hasDerivAt 0 d
  have u := ((ExitTransverse.cut v).hasFDerivAt.comp_hasDerivAt 0 r).unique k
  rwa [w] at u

end
end Three.ExitMix
