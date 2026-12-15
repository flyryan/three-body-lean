module

public import ThreeBody.SpaceFlyoutCoulombIntercept

/-! # First variation with drifting base point and a compact parameter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
/-- One may work along an arbitrary finer filter on which the periodic
parameter converges. No limit of that parameter on the full ray is required. -/
lemma along {K V : Type} [TopologicalSpace K] [TopologicalSpace V]
    {X : ℝ → K} {F : ℝ → V} {b : V} (hc : IsCompact (range X))
    (hs : ∀ (l : Filter ℝ), l ≤ atTop → ∀ x, Tendsto X l (𝓝 x) → Tendsto F l (𝓝 b)) :
    Tendsto F atTop (𝓝 b) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨x,_,hx⟩ := hc.ultrafilter_le_nhds' (Ultrafilter.map X u) (by
    rw [Ultrafilter.mem_map]
    exact Ultrafilter.mem_coe.mp (Eventually.of_forall (fun t => mem_range_self t)))
  rw [Ultrafilter.coe_map] at hx
  exact hs _ hu x hx

lemma first_variation {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : G → V} {x d : G} {b : V}
    {l : Filter ℝ} {z u : ℝ → G} {k : ℝ → ℝ}
    (hf : ContDiffAt ℝ 1 F x)
    (hd : HasDerivAt (fun s : ℝ => F (x+s • d)) b 0)
    (hz : Tendsto z l (𝓝 x)) (hu : Tendsto u l (𝓝 x))
    (hk : Tendsto (fun t => k t • (z t-u t)) l (𝓝 d)) :
    Tendsto (fun t => k t • (F (z t)-F (u t))) l (𝓝 b) := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have he : HasDerivAt (fun s : ℝ => x+s • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have h' := h
  rw [←(show x + (0:ℝ) • d = x by simp)] at h'
  have hb : b = (fderiv ℝ F x) d := by
    simpa using hd.unique (h'.comp_hasDerivAt (0:ℝ) he)
  have ho := (hf.hasStrictFDerivAt h one_ne_zero).isLittleO.comp_tendsto (hz.prodMk_nhds hu)
  have hs := ((Asymptotics.isBigO_refl k l).smul_isLittleO ho).norm_right
  have hq := (hs.tendsto_zero_of_tendsto hk.norm).add
    ((fderiv ℝ F x).continuous.continuousAt.tendsto.comp hk)
  rw [zero_add,←hb] at hq
  apply hq.congr'
  filter_upwards with t
  simp only [Function.comp_def]
  rw [map_smul,smul_sub,sub_add_cancel]

end Tidal.LongRange

end ThreeBody.Space
