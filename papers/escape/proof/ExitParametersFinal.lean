import ExitParametersMoving

/-! The derivative of the divided difference has the required joint limit. -/
namespace Three.ExitParameters
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


lemma scale_limit (s : ℝ) : Tendsto Prod.fst (around s) (𝓝 (0:ℝ)) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

lemma state (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun z : ℝ × ℝ => (X m g v b q h z.1 z.2,W m g v b q h z.1 z.2))
      (around s) (𝓝 (X m g v b q h 0 s,W m g v b q h 0 s)) :=
  (position c g b (scale_limit s) tendsto_snd e).prodMk_nhds
    (velocity c g b (scale_limit s) tendsto_snd e)

lemma field_eq :
    integrand m g v b q h t s=ExitSmooth.field m v g (X m g v b q h t s,W m g v b q h t s) := rfl

set_option maxHeartbeats 680000 in
theorem joint (c : TailChart.Branch m v q h) (p : Scalene v) (e : 1<s)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (g : ℝ) (b : Point) :
    Tendsto (fun z : ℝ × ℝ => integrand m g v b q h z.1 z.2) (around s)
      (𝓝 (integrand m g v b q h 0 s)) := by
  have n : ExitImpulse.regular v (X m g v b q h 0 s) := by rwa [X_zero]
  simp_rw [field_eq]
  exact (ExitSmooth.continuous p n m g (W m g v b q h 0 s)).tendsto.comp (state c g b e)

theorem local_rate (c : TailChart.Branch m v q h) (p : Scalene v) (e : 1<s)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (g : ℝ) (b : Point) :
    ∀ᶠ z in around s, HasDerivAt (divided m g v b q h z.1) (integrand m g v b q h z.1 z.2) z.2 := by
  have n : ExitImpulse.regular v (X m g v b q h 0 s) := by rwa [X_zero]
  have a:=(position c g b (scale_limit s) tendsto_snd e).eventually (ExitSmooth.stable p n)
  have k:=(scale_limit s).eventually (solution_near c g b)
  have i : ∀ᶠ z in around s, 1<z.2 := tendsto_snd.eventually (lt_mem_nhds e)
  have j : ∀ᶠ z in around s, 0<z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [a,k,i,j] with z z₁ z₂ z₃ z₄
  exact ExitFamily.ordinary p z₃ z₄.ne' z₂ z₁

end
end Three.ExitParameters
