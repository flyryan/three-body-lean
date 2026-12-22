import OpenResponseOrdinary

/-! Control ordinary derivatives in a product neighborhood of scale and clock. -/
namespace Three.OpenResponse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology OpenRegular TailKernel TailChart TailFlight OpenRay ExitFlight ExitFamily ExitExchange ExitParameters
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {H : Track} {h : Params → Track} {b : Point}

lemma field_eq :
    integrand m g v b q h t s=OpenRegular.field m v g (X m g v b q h t s,W m g v b q h t s) := rfl

set_option maxHeartbeats 680000 in
theorem joint (c : TailChart.Branch m v q h) (p : Apart v) (e : 1<s)
    (r : Ahead v (ExitLine.line s v q)) (g : ℝ) (b : Point) :
    Tendsto (fun z : ℝ × ℝ => integrand m g v b q h z.1 z.2) (around s)
      (𝓝 (integrand m g v b q h 0 s)) := by
  have n : Ahead v (X m g v b q h 0 s) := by rwa [X_zero]
  simp_rw [field_eq]
  exact (OpenRegular.continuous p n m g (W m g v b q h 0 s)).tendsto.comp (state c g b e)

theorem local_rate (c : TailChart.Branch m v q h) (p : Apart v) (e : 1<s)
    (r : Ahead v (ExitLine.line s v q)) (g : ℝ) (b : Point) :
    ∀ᶠ z in around s, HasDerivAt (divided m g v b q h z.1) (integrand m g v b q h z.1 z.2) z.2 := by
  have n : Ahead v (X m g v b q h 0 s) := by rwa [X_zero]
  have a:=(position c g b (scale_limit s) tendsto_snd e).eventually (OpenRegular.stable n)
  have k:=(scale_limit s).eventually (solution_near c g b)
  have i : ∀ᶠ z in around s, 1<z.2 := tendsto_snd.eventually (lt_mem_nhds e)
  have j : ∀ᶠ z in around s, 0<z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [a,k,i,j] with z z₁ z₂ z₃ z₄
  exact ordinary p z₃ z₄.ne' z₂ z₁

end
end Three.OpenResponse
