module

public import ThreeBody.SpatialImprintFull
public import ThreeBody.SpatialBinaryStart

/-! # Moving a collision away from the launch date -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Burrau (pair)
open Ejection.Line (pt)

namespace Fork

lemma shifted_puncture (s a : ℝ) :
    Tendsto (fun u => u+a) (𝓝[≠] s) (𝓝[≠] (s+a)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact fun h => hu (add_right_cancel h)

lemma shifted_crossing {p q : ℝ → E} (h : Crossing p q (s+a)) :
    Crossing (fun u => p (u+a)) (fun u => q (u+a)) s := by
  obtain ⟨h,d,hd,hr⟩ := h
  exact ⟨(h.hasDerivAt.comp_add_const s a).differentiableAt,d,hd,
    hr.comp (shifted_puncture s a)⟩

lemma shifted_laws (h : Physical M e f (s+a)) :
    Physical M e (fun u => f (u+a)) s := by
  refine ⟨h.apart,h.cont.comp (f:=fun u => u+a) (continuousAt_id.add continuousAt_const),
    (h.center.hasDerivAt.comp_add_const s a).differentiableAt,?_,
    fun hc => shifted_crossing (h.first hc),fun hc => shifted_crossing (h.second hc),
    fun hc => shifted_crossing (h.last hc)⟩
  intro ho
  obtain ⟨he,hf,hg⟩ := h.regular ho
  refine ⟨?_,(hf.hasDerivAt.comp_add_const s a).differentiableAt,?_⟩
  · rwa [deriv_comp_add_const]
  rw [show deriv (fun u => f (u+a))=(fun u => deriv f (u+a)) from
    funext (deriv_comp_add_const f a)]
  exact hg.comp_add_const s a

lemma shift (H : Flight M e D f) (ha : a∈D) :
    Flight M e ((fun u => u+a) ⁻¹' D) (fun u => f (u+a)) :=
  ⟨H.isOpen.preimage (continuous_id.add continuous_const),
    (Homeomorph.addRight a).isPreconnected_preimage.mpr H.interval,
    by simpa using ha,fun _ ht => shifted_laws (H.laws _ ht)⟩

lemma date (H : Flight M e D f) (ha : a∈D) (ho : Sundman.ordinary (f a)) :
    ∃ F g, MaximalFlight M (f a) (deriv f a) F g ∧
      M.energyOf (f a) (deriv f a)=e ∧ -a ∈ F ∧
      (g =ᶠ[𝓝 (-a)] fun u => f (u+a)) ∧ ∀ u, u+a∈D → u∈F ∧ g u=f (u+a) := by
  obtain ⟨F,g,K⟩ := spatial M _ _ ho
  obtain ⟨he,hv,_⟩ := (H.laws a ha).regular ho
  have h := shift H ha
  have hr : HasDerivAt (fun u => f (u+a)) (deriv f a) 0 :=
    HasDerivAt.comp_add_const 0 a (by simpa using hv.hasDerivAt)
  obtain ⟨hd,hg⟩ := K.longest _ _ _ h (by simp) hr
  have hm : -a ∈ (fun u => u+a) ⁻¹' D := by simpa using H.origin
  exact ⟨F,g,K,he,hd hm,Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hm) hg,
    fun _ h₁ => ⟨hd h₁,hg h₁⟩⟩

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
