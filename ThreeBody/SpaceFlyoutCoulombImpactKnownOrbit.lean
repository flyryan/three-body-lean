module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownLabels
public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesBoundary
public import ThreeBody.SpatialFourthUniversal

/-! # Full known-parameter reconstruction with no prescribed energy -/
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

open Alternatives

/-- With the mass list and gravity fixed, three extra coefficients
complete the sixteenth-order reading. No assumption on the competing
energy, momentum or contact label is needed. -/
theorem sparse_orbit (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈D' ∧ Jet 16 (inertiaAt M f) t (inertiaAt M f') t ∧
      Extra (inertiaAt M f) t (inertiaAt M f') t) ↔ FixedOrbit M Q V Q' V' D D' f f' := by
  constructor
  · rintro ⟨ht',h,hx⟩
    have he : M.energyOf Q V=M.energyOf Q' V' := by
      by_contra hh
      exact (energy_test H K ht ht' hb h hh).2 hx
    exact (sixteen_orbit H K he.symm ht hb).mp ⟨ht',h⟩
  intro he
  obtain ⟨ht',hh⟩ := chart_record (he.record H K) H ht 20
  exact ⟨ht',hh.mono (by decide),extra_jet hh⟩

/-- Twenty suffices at every binary, for every choice of positive masses. -/
theorem twenty_orbit (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈D' ∧ Jet 20 (inertiaAt M f) t (inertiaAt M f') t) ↔
      FixedOrbit M Q V Q' V' D D' f f' := by
  refine ⟨fun h => ?_,fun he => chart_record (he.record H K) H ht 20⟩
  exact (sparse_orbit H K ht hb).mp ⟨h.1,h.2.mono (by decide),extra_jet h.2⟩

theorem twenty_start (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈D' ∧ Jet 20 (inertiaAt M f) t (inertiaAt M f') t) ↔ FixedStart M Q V Q' V' :=
  (twenty_orbit H K ht hb).trans ⟨FixedOrbit.start,fun h => h.orbit H K⟩

theorem twenty_named (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (ht : t∈D) (hb : ¬Sundman.ordinary (f t))
    (hab : M.m₁≠M.m₂) (hac : M.m₁≠M.m₃) (hbc : M.m₂≠M.m₃) :
    (t∈D' ∧ Jet 20 (inertiaAt M f) t (inertiaAt M f') t) ↔
      Congruence.Together Q V Q' V' D D' f f' :=
  (twenty_orbit H K ht hb).trans
    ⟨fun h => h.named hab hac hbc,fun h => ⟨.abc,rfl,h⟩⟩

/-- In particular the known-parameter conclusion holds at sixteen
whenever no spectator weighs more than eleven times its pair. -/
theorem sixteen (hm : SixteenRange M) (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈D' ∧ Jet 16 (inertiaAt M f) t (inertiaAt M f') t) ↔
      FixedOrbit M Q V Q' V' D D' f f' := by
  refine ⟨fun h => ?_,fun he => chart_record (he.record H K) H ht 16⟩
  have he : M.energyOf Q V=M.energyOf Q' V' := by
    by_contra hh
    exact (energy_test H K ht h.1 hb h.2 hh).1 hm
  exact (sixteen_orbit H K he.symm ht hb).mp h

/-- Require a method to work at all contacts with these parameters,
allowing every energy and angular momentum on both sides. -/
def Suffices (M : Masses) (n : ℕ) : Prop :=
  ∀ {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {t : ℝ},
    MaximalFlight M Q V D f → t∈D → ¬Sundman.ordinary (f t) → Identifies n M Q V D f t

lemma suffices_of_twenty (M : Masses) (hn : 20≤n) : Suffices M n := by
  intro Q V D f t H ht hb Q' V' D' f' K
  refine ⟨fun h => ?_,fun he => chart_record (he.record H K) H ht n⟩
  exact (twenty_orbit H K ht hb).mp ⟨h.1,h.2.mono hn⟩

lemma necessary (h : Suffices M n) : 16≤n := by
  apply (fixed_iff M 0 n).mp
  intro Q V P W D F f g t H K _ _ ht hb
  exact h H ht hb K

theorem sixteen_iff (h : SixteenRange M) : Suffices M n ↔ 16≤n := by
  refine ⟨necessary,?_⟩
  intro hn Q V D f t H ht hb Q' V' D' f' K
  refine ⟨fun k => ?_,fun he => chart_record (he.record H K) H ht n⟩
  exact (sixteen h H K ht hb).mp ⟨k.1,k.2.mono hn⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
