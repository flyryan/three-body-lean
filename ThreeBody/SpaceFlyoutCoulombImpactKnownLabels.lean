module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownPhysical

/-! # Recovering energy without supplying any collision label -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

open Ejection.Cycle (labels masses)
local notation "rot" => Ejection.Cycle.next

/-- Check only the three possible choices of spectator. A failed check
does not imply ambiguity. -/
def SixteenRange (M : Masses) : Prop :=
  ¬Outlier M ∧ ¬Outlier (masses M) ∧ ¬Outlier (masses (masses M))

lemma range_of_bounds (ha : M.m₁≤11*(M.m₂+M.m₃))
    (hb : M.m₂≤11*(M.m₃+M.m₁)) (hc : M.m₃≤11*(M.m₁+M.m₂)) :
    SixteenRange M :=
  ⟨fun h => ha.not_gt h.1, fun h => hb.not_gt h.1, fun h => hc.not_gt h.1⟩

lemma tied_back (h : Jet n (inertiaAt M f) s (inertiaAt M f') t) :
    Jet n (inertiaAt (masses M) (rot f)) s (inertiaAt (masses M) (rot f')) t := by
  have he (g : ℝ → Triple3) : inertiaAt (masses M) (rot g)=inertiaAt M g :=
    funext fun _ => Ejection.Cycle.spread _ _
  rwa [he,he]

lemma extra_back (h : ¬Extra (inertiaAt (masses M) (rot f)) s
    (inertiaAt (masses M) (rot f')) t) : ¬Extra (inertiaAt M f) s (inertiaAt M f') t := by
  have he (g : ℝ → Triple3) : inertiaAt (masses M) (rot g)=inertiaAt M g :=
    funext fun _ => Ejection.Cycle.spread _ _
  rwa [he,he] at h

lemma energies_back (h : M.energyOf Q V ≠ M.energyOf Q' V') :
    (masses M).energyOf (labels Q) (labels V) ≠ (masses M).energyOf (labels Q') (labels V') := by
  rwa [Ejection.Cycle.energy,Ejection.Cycle.energy]

/-- Even at different dates, equal readings through sixteen imply equal
energy unless the masses pass a strict necessary test and at least one
of three explicitly indexed later rows differs. Neither collision
label is prescribed. -/
theorem energy_test (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s∈D) (ht : t∈D')
    (hb : ¬Sundman.ordinary (f s))
    (h : Jet 16 (inertiaAt M f) s (inertiaAt M f') t)
    (he : M.energyOf Q V≠M.energyOf Q' V') :
    ¬SixteenRange M ∧ ¬Extra (inertiaAt M f) s (inertiaAt M f') t := by
  obtain ⟨_,⟨h₀,_⟩|⟨h₀,_⟩|⟨h₀,_⟩⟩ := (hit_iff (M:=M)).mp hb
  · obtain ⟨hp,hq⟩ := paired H K hs ht (collision_gap h₀) h he
    exact ⟨fun v => v.1 hp,hq⟩
  · obtain ⟨hp,hq⟩ := paired (cycle_maximal H) (cycle_maximal K) hs ht
      (collision_gap h₀) (tied_back h) (energies_back he)
    exact ⟨fun v => v.2.1 hp,extra_back hq⟩
  obtain ⟨hp,hq⟩ := paired (cycle_maximal (cycle_maximal H)) (cycle_maximal (cycle_maximal K))
    hs ht (collision_gap h₀) (tied_back (tied_back h)) (energies_back (energies_back he))
  exact ⟨fun v => v.2.2 hp,extra_back (extra_back hq)⟩

theorem twenty_energy (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s∈D) (ht : t∈D')
    (hb : ¬Sundman.ordinary (f s))
    (h : Jet 20 (inertiaAt M f) s (inertiaAt M f') t) :
    M.energyOf Q V=M.energyOf Q' V' := by
  by_contra he
  exact (energy_test H K hs ht hb (h.mono (by decide)) he).2 (extra_jet h)

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
