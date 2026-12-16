module

public import ThreeBody.SpatialSignalLaunch
public import ThreeBody.SpaceFlyoutCoulombImpactOneLate
public import ThreeBody.SpaceFlyoutCoulombImpactRunOrbit

/-! # Remote observations of collision data -/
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

/-- Either finitely many derivatives at launch or samples accumulating at
any common interior date. The bodies can be in binary collision at that date. -/
def Readings (n : ℕ) (M N : Masses) (D F : Set ℝ) (f g : ℝ → Triple3) :=
  (∀ i ≤ n, iteratedDeriv i (inertiaAt M f) 0 = iteratedDeriv i (inertiaAt N g) 0) ∨
  ∃ t ∈ D ∩ F, ∃ᶠ u in 𝓝[≠] t, inertiaAt M f u = inertiaAt N g u

def Sufficient (n : ℕ) :=
  ∀ {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3},
    MaximalFlight M P V D f → MaximalFlight N Q W F g →
    Sundman.ordinary P → Sundman.ordinary Q →
    Readings n M N D F f g → Signal.SameRecord M N D F f g

theorem uniform_order : ∃ n, Sufficient n := by
  obtain ⟨n,h⟩ := Signal.finite_launch
  refine ⟨n,?_⟩
  intro M N P V Q W D F f g H K hp hq he
  rcases he with hu|⟨t,ht,hu⟩
  · exact (h H K hp hq).mp hu
  exact Signal.from_samples H K hp hq ht hu

lemma local_record (H : MaximalFlight M P V D f) (hh : Signal.SameRecord M N D F f g)
    (ht : t ∈ D) : t ∈ F ∧ inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g := by
  refine ⟨hh.lifetime ▸ ht,?_⟩
  filter_upwards [H.flight.isOpen.mem_nhds ht] with u hu
  exact hh.size hu

/-- Transfer to two distinct omitted masses. The comparison data may all be
taken away from both contacts. No total mass or list of masses is assumed. -/
theorem two_from_readings (hn : Sufficient n)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) (he : Readings n M N D F f g)
    (hs : s ∈ D) (ht : t ∈ D)
    (ha : Excluded M f s a) (hb : Excluded M f t b) (hne : a ≠ b)
    (hd : deriv (inertiaAt M f) s ≠ 0) (hg : M.G=N.G) :
    (∃ c, VisitsTwo M f s t a b c ∧ VisitsTwo N g s t a b c) ∧
    (inertiaAt M f s ≠ inertiaAt M f t →
      M.energyOf P V=N.energyOf Q W ∧ spinSquare M P V=spinSquare N Q W) := by
  have h := hn H K hp hq he
  obtain ⟨hs',h₁⟩ := local_record H h hs
  obtain ⟨ht',h₂⟩ := local_record H h ht
  exact two_masses H K hs ht hs' ht' h₁ h₂ ha hb hne hd hg

end ThreeBody.Space.Tidal.LongRange.Impact
