module

public import ThreeBody.SpatialSignalSpectrum

/-! # All mass lists from finite launch measurements -/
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

/-- A competitor with an ordinary launch, using no collision observations. -/
def FitsJet (n : ℕ) (N : Masses) (p : ℝ → ℝ) :=
  ∃ Q W F g, MaximalFlight N Q W F g ∧ Sundman.ordinary Q ∧
    ∀ i ≤ n, iteratedDeriv i p 0 = iteratedDeriv i (inertiaAt N g) 0

lemma tail_of_record (ho : Outcome D f) (h : Signal.SameRecord M N D F f g) :
    (∀ᶠ t in atTop, t ∈ F) ∧ inertiaAt M f =ᶠ[atTop] inertiaAt N g := by
  have ht := eventually_in ho
  exact ⟨h.lifetime ▸ ht,ht.mono fun _ h₀ => h.size h₀⟩

theorem allowed_record (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Outcome D f) (hc : Contacts f) (he : Signal.SameRecord M N D F f g)
    (hr : compatible M.G N.G r) :
    N.energyOf Q W=M.energyOf P V ∧ spinSquare N Q W=spinSquare M P V ∧ Allowed M N r := by
  obtain ⟨ht,hp⟩ := tail_of_record ho he
  obtain ⟨h₁,h₂,L,_,hl,hs,_⟩ := (Often.record H ho hc ht hp).weigh H K ho hr
  exact ⟨h₁,h₂,L,hl,hs⟩

theorem measured (hn : Sufficient n)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q)
    (ho : Outcome D f) (hc : Contacts f) (he : Readings n M N D F f g)
    (hg : M.G=N.G) :
    D=F ∧ N.energyOf Q W=M.energyOf P V ∧ spinSquare N Q W=spinSquare M P V ∧
      ∃ L, Listed N L ∧ Echo.SamePair M L := by
  have hh := hn H K hp hq he
  obtain ⟨ht,hg'⟩ := tail_of_record ho hh
  exact ⟨hh.lifetime,from_tail H K ho hc ht hg' hg⟩

/-- One finite order works for the complete list of all compatible masses
even when the total mass and gravity are both allowed to vary. -/
theorem finite_mass_lists :
    ∃ n : ℕ, ∀ {M N : Masses} {P V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {r : ℝ},
      MaximalFlight M P V D f → Sundman.ordinary P → Outcome D f → Contacts f →
      compatible M.G N.G r → (FitsJet n N (inertiaAt M f) ↔ Allowed M N r) := by
  obtain ⟨n,hn⟩ := Signal.finite_launch
  refine ⟨n,?_⟩
  intro M N P V D f r H hp ho hc hr
  constructor
  · rintro ⟨Q,W,F,g,K,hq,hi⟩
    exact (allowed_record H K ho hc ((hn H K hp hq).mp hi) hr).2.2
  intro ha
  obtain ⟨Q,W,g,K,hq,he⟩ := attained H hp hr ha
  have h₀ := H.flight.origin
  have hh : inertiaAt M f =ᶠ[𝓝 (0:ℝ)] inertiaAt N g := by
    filter_upwards [H.flight.isOpen.mem_nhds h₀] with t ht
    exact he ht
  exact ⟨Q,W,D,g,K,hq,fun i _ => hh.iteratedDeriv_eq i⟩

end ThreeBody.Space.Tidal.LongRange.Impact
