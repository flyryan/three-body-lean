module

public import ThreeBody.SpaceFlyoutCoulombReturns

/-! # Classifying a whole forward motion from the scalar centered inertia -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

/-- Every input of this rule is scalar. The masses in M include the constant G.
No velocity, energy, regularized clock or time derivative is supplied. -/
def Reading (M : Masses) (p : ℝ → ℝ) (m : Mode) : Prop :=
  (m = .confined ∧ Limited p) ∨ (m = .oscillatory ∧ Visits p) ∨
    (Tendsto p atTop atTop ∧ UnboundedTrace M p m)

/-- Independently, classify using the three physical distances in ordinary time. -/
def Fate (M : Masses) (f : ℝ → Triple3) (m : Mode) : Prop :=
  (m = .confined ∧ ∃ b, ∀ t ≥ 0, spanAt f t ≤ b) ∨
    (m = .oscillatory ∧ Visits (spanAt f)) ∨
    (Tendsto (spanAt f) atTop atTop ∧ Distances M f m)

/-- Additional dynamical conclusions, without adding inputs to either rule. -/
def Detail (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Mode → Prop
  | .confined | .oscillatory => e < 0
  | u => Facts M e D f u

theorem Reading.unique (h : Reading M p m) (k : Reading M p m') : m = m' := by
  unfold Reading at h k
  rw [visits_iff] at h k
  rcases h with ⟨rfl,h⟩|⟨rfl,h,h'⟩|⟨hi,h⟩ <;>
    rcases k with ⟨rfl,k⟩|⟨rfl,k,k'⟩|⟨ki,k⟩
  · rfl
  · exact (k h).elim
  · exact (h.excludes ki).elim
  · exact (h k).elim
  · rfl
  · exact (h' ki).elim
  · exact (k.excludes hi).elim
  · exact (k' hi).elim
  exact h.unique k

variable (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
include H hd

/-- The exact connection with the three observed separations. -/
theorem reading_iff (m : Mode) : Reading M (inertiaAt M f) m ↔ Fate M f m := by
  unfold Reading Fate
  rw [confined_iff,whole H.flight hd,visits_span]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  rw [←divergent_iff M]
  exact and_congr_right fun hi => persistent_iff H hd hi m

theorem reading_exists : ∃! m, Reading M (inertiaAt M f) m := by
  suffices hh : ∃ m, Reading M (inertiaAt M f) m by
    obtain ⟨m,hm⟩ := hh
    exact ⟨m,hm,fun _ h => h.unique hm⟩
  by_cases hb : Limited (inertiaAt M f)
  · exact ⟨.confined,Or.inl ⟨rfl,hb⟩⟩
  by_cases hi : Tendsto (inertiaAt M f) atTop atTop
  · obtain ⟨m,h⟩ := expanding H hd hi
    exact ⟨m,Or.inr (Or.inr ⟨hi,h.trace⟩)⟩
  exact ⟨.oscillatory,Or.inr (Or.inl ⟨rfl,(visits_iff _).mpr ⟨hb,hi⟩⟩)⟩

theorem detail (h : Reading M (inertiaAt M f) m) :
    Detail M (M.energyOf Q V) D f m := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨hi,h⟩
  · exact negative H hd h.excludes
  · exact negative H hd ((visits_iff _).mp h).2
  obtain ⟨n,hg⟩ := expanding H hd hi
  obtain rfl := h.unique hg.trace
  have hh := hg.facts
  cases m <;> first | exact hh | exact False.elim hh

/-- All seven cases, including regularized binary encounters.
This is a classification by limits, without a finite stopping claim. -/
theorem scalar_readout :
    (∃! m, Reading M (inertiaAt M f) m) ∧
    (∃! m, Fate M f m) ∧
    (∀ m, Reading M (inertiaAt M f) m ↔ Fate M f m) ∧
    (∀ m, Reading M (inertiaAt M f) m → Detail M (M.energyOf Q V) D f m) := by
  refine ⟨reading_exists H hd,?_,reading_iff H hd,fun _ h => detail H hd h⟩
  simpa only [←reading_iff H hd] using reading_exists H hd

end Inertia

end Tidal.LongRange

end ThreeBody.Space
