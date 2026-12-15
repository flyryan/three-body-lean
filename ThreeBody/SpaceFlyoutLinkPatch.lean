module

public import ThreeBody.SpaceFlyoutLinkImpulse

/-! # Continuity restores the regularized equations at all contacts -/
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

open RadialPhase (instant)
variable {g : Leg M f}

structure Ray (g : Leg M f) (α : ℝ → ℝ) : Prop extends Change f α where
  beginAt : g.T = 0
  launch : Sundman.ordinary (f 0)

namespace Ray
variable (H : Ray g α)
include H

lemma after (hs : 0 ≤ s) : g.T ≤ α s := H.beginAt.le.trans (H.nonneg hs)

lemma reference {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ ψ : ℝ → X} (hc : ∀ t, g.T < t → ContinuousAt φ t)
    (hv : ∀ t, g.T < t → ContinuousAt ψ t)
    (hd : ∀ t, g.T ≤ t → Sundman.ordinary (f t) →
      ∃ b, HasDerivAt φ b t ∧ lengthAt f t • b = ψ t)
    (hs : 0 ≤ s) : HasDerivAt (φ ∘ α) (ψ (α s)) s := by
  have h (u : ℝ) (hu : 0 ≤ u) (ho : Sundman.ordinary (f (α u))) :
      HasDerivAt (φ ∘ α) (ψ (α u)) u := by
    obtain ⟨_,he,hb⟩ := hd _ (H.after hu) ho
    exact hb ▸ he.scomp u (H.rate _ hu)
  rcases hs.eq_or_lt with he|ht
  · exact h s hs (by rw [←he,H.start];exact H.launch)
  have ha : g.T < α s := by
    rw [H.beginAt]
    exact H.start.ge.trans_lt (H.increasing (mem_Ici.mpr le_rfl) hs ht)
  have hu := (H.rate _ hs).continuousAt
  have htend : Tendsto α (𝓝[≠] s) (𝓝[≠] (α s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u he hu'
    exact fun hq => he (H.increasing.injOn hu'.le hs hq)
  apply BoundedPair.patch_rate ((hc _ ha).comp hu) (g := ψ ∘ α) ((hv _ ha).comp hu)
  filter_upwards [htend.eventually (g.physical ha.le).isolated,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u ho hu'
  exact h u hu'.le ho

end Ray

end Slow

end Shooting
end Tidal

end ThreeBody.Space
