module

public import ThreeBody.SpaceFlyoutLinkRange

/-! # An inverse time change which tolerates exact contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

lemma inverse_rate {a : ℝ → ℝ} (hc : Continuous a) (hs : StrictMono a)
    (ht : t ∈ range a) (ha : HasDerivAt a r (Function.invFun a t)) (hr : 0 < r) :
    HasDerivAt (Function.invFun a) r⁻¹ t := by
  have hop : IsOpen (range a) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨u,rfl⟩
    exact mem_of_superset (Icc_mem_nhds (hs (sub_one_lt u)) (hs (lt_add_one u)))
      (fun _ h => intermediate_value_univ _ _ hc h)
  have hh : a ∘ Function.invFun a =ᶠ[𝓝 t] id :=
    eventually_of_mem (hop.mem_nhds ht) fun _ h => Function.invFun_eq h
  have he := (isPreconnected_univ.image a hc.continuousOn).ordConnected
  rw [image_univ] at he
  have hi : ContinuousAt (Function.invFun a) t := by
    apply (hs.isEmbedding_of_ordConnected he).tendsto_nhds_iff.mpr
    rw [Function.invFun_eq ht]
    exact tendsto_id.congr' hh.symm
  exact HasDerivAt.of_local_left_inverse hi ha hr.ne' hh

theorem change_exists (H : Flight M e D f) (hf : Ici 0 ⊆ D) (hL : 0 < L)
    (h : ∀ t ≥ 0, lengthAt f t ≤ L) (ha : ∀ t ≥ 0, 0 < separation (f t)) :
    ∃ α, Change f α := by
  obtain ⟨z,F⟩ := H.follows
  let u := Function.invFun (count M e z)
  have hs := strict_count F.run
  have hi (s : ℝ) (ht : 0 ≤ s) : count M e z (u s) = s := Function.invFun_eq (covers F hf hL h ht)
  have hu (s : ℝ) (ht : 0 ≤ s) : 0 ≤ u s := by
    apply hs.le_iff_le.mp
    rwa [count_zero,hi s ht]
  refine ⟨clock M e z ∘ u,?_,?_,?_,?_⟩
  · have h₀ : u 0 = 0 := hs.injective ((hi 0 le_rfl).trans (count_zero _ _ _).symm)
    rw [Function.comp_apply,h₀,clock_zero]
  · intro s h₁ t h₂ hst
    apply F.run.increasing
    apply hs.lt_iff_lt.mp
    rwa [hi s h₁,hi t h₂]
  · refine tendsto_atTop.mpr fun x => ?_
    obtain ⟨b,hb,he⟩ := value F hf (le_max_right x 0)
    filter_upwards [eventually_ge_atTop (count M e z b),eventually_ge_atTop 0] with s h₁ h₂
    have hl : b ≤ u s := hs.le_iff_le.mp (by rwa [hi s h₂])
    exact (le_max_left x 0).trans (he ▸ F.run.increasing.monotone hl)
  · intro s ht
    have hx := hu s ht
    obtain ⟨h₁,h₂⟩ := shown_edges F hf hx
    have hv := ha (clock M e z (u s)) (by
      simpa only [clock_zero] using F.run.increasing.monotone hx)
    rw [←h₂,lt_min_iff] at hv
    have hr : 0 < rate M e (z (u s)) :=
      mul_pos (mul_pos (β_pos _ _ _) hv.1) hv.2
    have hd : HasDerivAt u (rate M e (z (u s)))⁻¹ s :=
      inverse_rate (count_cont F.run) hs (covers F hf hL h ht) (count_deriv F.run _) hr
    have hg := (F.run.clock_deriv (u s)).comp s hd
    rw [factor,mul_inv_cancel_right₀ hr.ne',h₁] at hg
    exact hg

end Slow

end Shooting
end Tidal

end ThreeBody.Space
