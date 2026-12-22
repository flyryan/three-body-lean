import ExitInputFinal

/-! Take the large-time condition first, then the small-scale limit. -/
namespace Three.ExitUniform
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog ExitInput
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


lemma exchange {Y : Type} [TopologicalSpace Y] {P : Y → Prop} {y : Y}
    {Z : ℝ→ℝ→Y} (a : Tendsto (fun s=>Z s 0) atTop (𝓝 y))
    (c : ∀ s, ContinuousAt (Z s) 0) (j : ∀ᶠ x in 𝓝 y,P x) :
    ∀ᶠ s in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),P (Z s t) := by
  filter_upwards [a.eventually j.eventually_nhds] with s e
  exact ((c s).eventually e).filter_mono nhdsWithin_le_nhds

lemma address_limit (g δ : ℝ) :
    Tendsto (fun s:ℝ=>address g δ s 0) atTop (𝓝 0) := by
  have p : Tendsto (fun s:ℝ=>(-(δ/g))*s⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (-(δ/g))
  have q : Tendsto (fun s:ℝ=>((0:ℝ),-(δ/g)*s⁻¹)) atTop (𝓝 (0,0)):=
    tendsto_const_nhds.prodMk_nhds p
  simpa only [address,zero_div,zero_mul,zero_sub,div_eq_mul_inv,Prod.mk_zero_zero]
    using! q

lemma address_cont (g δ s : ℝ) : ContinuousAt (address g δ s) 0 :=
  (continuousAt_id.div_const s).prodMk_nhds
    (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div_const s)

lemma scaled_cont (r : J) : Continuous (fun H:Track=>scale H r) :=
  (continuous_const (y:=(r:ℝ))).smul (continuous_pi fun i =>
    (ContinuousMap.compCLM ℝ ℝ (zoom r)).continuous.comp (continuous_apply i))

end
end Three.ExitUniform
