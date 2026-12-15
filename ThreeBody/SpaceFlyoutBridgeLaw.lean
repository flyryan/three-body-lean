module

public import ThreeBody.SpaceFlyoutShort

/-! # A continuous acceleration across an isolated exceptional instant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- A local antiderivative suffices. Values away from the chosen open
interval do not enter the assertion. -/
lemma primitive_near {g : ℝ → E} (hg : ∀ᶠ u in 𝓝 t, ContinuousAt g u) :
    ∃ G : ℝ → E, ∀ᶠ u in 𝓝 t, HasDerivAt G (g u) u := by
  obtain ⟨a,b,ht,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hg
  have hc : ContinuousOn g (Ioo a b) := fun u hu =>
    (show ContinuousAt g u from hI hu).continuousWithinAt
  refine ⟨fun v => ∫ u in t..v, g u,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (ordConnected_Ioo.uIcc_subset ht hu)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo u hu) (hI hu)

/-- If the first derivative exists even at the exceptional time and
the proposed acceleration extends continuously there, the second
derivative agrees as well. No limit of the velocity is postulated. -/
lemma restore_acceleration {y g : ℝ → E}
    (hy : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ y u)
    (hg : ∀ᶠ u in 𝓝 t, ContinuousAt g u)
    (ha : ∀ᶠ u in 𝓝[≠] t, HasDerivAt (deriv y) (g u) u) :
    HasDerivAt (deriv y) (g t) t := by
  obtain ⟨G,hG⟩ := primitive_near hg
  obtain ⟨K,hK⟩ := primitive_near (g := G) (hG.mono fun _ hu => hu.continuousAt)
  let F := fun u => y u - K u
  have hd : ∀ᶠ u in 𝓝 t, HasDerivAt F (deriv y u-G u) u :=
    (hy.and hK).mono fun _ hu => hu.1.hasDerivAt.sub hu.2
  have he : deriv F =ᶠ[𝓝 t] fun u => deriv y u-G u := hd.mono fun _ hu => hu.deriv
  have hb : HasDerivAt (deriv F) 0 t := by
    apply bridge hd.self_of_nhds.differentiableAt
    filter_upwards [ha,mem_nhdsWithin_of_mem_nhds hd,mem_nhdsWithin_of_mem_nhds hG,
      mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr he)] with u hu hv hw hh
    refine ⟨hv.differentiableAt,?_⟩
    have hz := hu.sub hw
    rw [sub_self] at hz
    exact hz.congr_of_eventuallyEq hh
  have hf := hb.add hG.self_of_nhds
  rw [zero_add] at hf
  apply hf.congr_of_eventuallyEq
  filter_upwards [he] with u hu
  simp only [Pi.add_apply,hu,sub_add_cancel]

end Ejection
end Tidal

end ThreeBody.Space
