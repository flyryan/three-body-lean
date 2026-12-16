module

public import ThreeBody.SpatialSignalLifetime

/-! # A common set of readings with an accumulation point determines the entire record -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

lemma agree_overlap (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (hx : Sundman.ordinary X) (hy : Sundman.ordinary Y) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    ∀ u ∈ D ∩ F, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g := by
  have hs : IsPreconnected (D ∩ F) :=
    (H.flight.interval.ordConnected.inter K.flight.interval.ordConnected).isPreconnected
  exact Branched.propagate hs (fun _ h => local_record H hx h.1)
    (fun _ h => local_record K hy h.2) ht
    ((local_record H hx ht.1).identity (local_record K hy ht.2) he)

theorem complete_record (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (hx : Sundman.ordinary X) (hy : Sundman.ordinary Y) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ y in 𝓝[≠] t, inertiaAt M f y = inertiaAt N g y) :
    D = F ∧ ∀ u ∈ D, inertiaAt M f =ᶠ[𝓝 u] inertiaAt N g := by
  have h := agree_overlap H K hx hy ht he
  have hd := same_interval H K (fun _ h₀ => (h _ h₀).self_of_nhds)
  exact ⟨hd,fun u hu => h u ⟨hu,hd ▸ hu⟩⟩

end ThreeBody.Space.Signal
