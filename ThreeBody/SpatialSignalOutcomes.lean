module

public import ThreeBody.SpatialSignalContact
public import ThreeBody.SpaceFlyoutCoulombCadence

/-! # Lifetimes, contact times and final motion from a local set of readings -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

open Tidal.LongRange
variable {e e' : ℝ}

open Tidal.LongRange.Inertia

/-- The domains agree, as do the size and every regular versus binary decision.
With common masses and gravity we can also compare all seven final motions. -/
structure SameRecord (M N : Masses) (D F : Set ℝ) (f g : ℝ → Triple3) : Prop where
  lifetime : D = F
  size : EqOn (inertiaAt M f) (inertiaAt N g) D
  encounters : ∀ t ∈ D, Sundman.ordinary (f t) ↔ Sundman.ordinary (g t)
  outcome : M = N → Ici 0 ⊆ D → ∀ m, Fate M f m ↔ Fate N g m

lemma same_outcome (H : MaximalFlight M X V D f) (K : MaximalFlight M Y W D g)
    (hd : Ici 0 ⊆ D) (he : EqOn (inertiaAt M f) (inertiaAt M g) D) (m : Mode) :
    Fate M f m ↔ Fate M g m := by
  let b := fun n : ℕ => ⌊Tidal.LongRange.radiusAt M f n⌋₊
  have ha : ∀ᶠ n in atTop, b n = ⌊Tidal.LongRange.radiusAt M g n⌋₊ := by
    filter_upwards with n
    have hn : (n:ℝ) ∈ D := hd (by simp)
    unfold b Tidal.LongRange.radiusAt
    rw [he hn]
  have hb : ∀ᶠ n in atTop, b n = ⌊Tidal.LongRange.radiusAt M f n⌋₊ := Eventually.of_forall (fun _ => rfl)
  exact ((integer_scale H hd hb).2.1 m).symm.trans ((integer_scale K hd ha).2.1 m)

/-- The common accumulation time may itself be a binary contact.
The observations need not include that time or lie on both sides of it. -/
theorem from_samples (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (hx : Sundman.ordinary X) (hy : Sundman.ordinary Y) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ u in 𝓝[≠] t, inertiaAt M f u = inertiaAt N g u) : SameRecord M N D F f g := by
  obtain ⟨rfl,h⟩ := complete_record H K hx hy ht he
  have heq : EqOn (inertiaAt M f) (inertiaAt N g) D := fun _ hu => (h _ hu).self_of_nhds
  refine ⟨rfl,heq,fun u hu => same_contacts H.flight K.flight ⟨hu,hu⟩ (h _ hu),?_⟩
  rintro rfl hd
  exact same_outcome H K hd heq

end ThreeBody.Space.Signal
