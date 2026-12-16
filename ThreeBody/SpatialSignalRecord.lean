module

public import ThreeBody.SpatialSignalSequence

/-! # One finite order controls every maximal size record, lifetime, contact time and fate -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}


/-- Universal quantification over both phase points, before either flight is chosen. -/
theorem all_jets :
    ∃ n : ℕ, ∀ p q : Point, (∀ i ≤ n, (jet i).val p = (jet i).val q) →
      ∀ i, (jet i).val p = (jet i).val q :=
  compare_finitely generators_finite (fun i => (jet i).val) (fun i => (jet i).property)

/-- Containment in the initial domain is all that is needed for the converse. -/
theorem SameRecord.derivatives (h : SameRecord M N D F f g) (H : Flight M x D f)
    (ht : t ∈ D) (n : ℕ) :
    iteratedDeriv n (inertiaAt M f) t = iteratedDeriv n (inertiaAt N g) t := by
  have he : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g :=
    eventually_of_mem (H.isOpen.mem_nhds ht) fun _ hu => h.size hu
  exact he.iteratedDeriv_eq _

/-- One order works for all positive masses, gravitational constants and ordinary
launches in space. Even the observation time may be any shared ordinary time.
There is no claim that this order is small or that distinct motions can be
distinguished from the scalar size alone. -/
theorem finite_record :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M X V D f → MaximalFlight N Y W F g →
      Sundman.ordinary X → Sundman.ordinary Y → t ∈ D ∩ F →
      Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t =
        iteratedDeriv i (inertiaAt N g) t) ↔ SameRecord M N D F f g) := by
  obtain ⟨n,hn⟩ := all_jets
  refine ⟨n,?_⟩
  intro M N X Y V W D F f g t H K hx hy ht ho hp
  refine ⟨fun h => ?_,fun h i _ => h.derivatives H.flight ht.1 i⟩
  have hj (i : ℕ) : iteratedDeriv i (inertiaAt M f) t = iteratedDeriv i (inertiaAt N g) t := by
    have hs := derivative_near H.flight ht.1 ho
    have hu := derivative_near K.flight ht.2 hp
    exact (hs i).self_of_nhds.trans ((hn (sample M f t) (sample N g t)
      (fun j hj => (hs j).self_of_nhds.symm.trans
        ((h j hj).trans (hu j).self_of_nhds)) i).trans (hu i).self_of_nhds.symm)
  have he := from_jet (local_record H hx ht.1) (local_record K hy ht.2)
    (smooth_record H.flight ht.1 ho) (smooth_record K.flight ht.2 hp) hj
  exact from_samples H K hx hy ht (he.filter_mono nhdsWithin_le_nhds).frequently

end ThreeBody.Space.Signal
