import ExitThirdValue

/-! Joint limit for the divided difference of the integrand. -/
namespace Three.ExitThird
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitDifferential
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


lemma moving_pair (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun z : ℝ × ℝ => ExitIncrement.pair m g v b q h 0 z.2)
      (around s) (𝓝 (ExitIncrement.pair m g v b q h 0 s)) :=
  (ExitParameters.position c g b tendsto_const_nhds tendsto_snd e).prodMk_nhds
    (ExitParameters.velocity c g b tendsto_const_nhds tendsto_snd e)

set_option maxHeartbeats 650000 in
theorem joint (c : TailChart.Branch m v q h) (p : Scalene v) (e : 1<s)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (g : ℝ) (b : Point) :
    Tendsto (fun z : ℝ × ℝ => integrand3 m g v b q h z.1 z.2)
      (around s) (𝓝 (rhs m g v b q h s)) := by
  have n : ExitImpulse.regular v (X m g v b q h 0 s) := by rwa [X_zero]
  simp only [integrand3,field_eq,rhs,ExitIncrement.pair]
  have u := ExitDifferential.moving
    (t₀:=fun z : ℝ × ℝ=>z.1⁻¹)
    (ExitSmooth.strict p n m g (W m g v b q h 0 s))
    (ExitParameters.state c g b e) (moving_pair c g b e) (ExitIncrement.both c g b e)
  unfold ExitIncrement.pair at u
  exact u

end
end Three.ExitThird
