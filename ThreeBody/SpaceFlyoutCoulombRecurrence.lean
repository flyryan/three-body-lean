module

public import ThreeBody.SpaceFlyoutCoulombCycling

/-! # A recurrence criterion without prior knowledge of the forward lifetime -/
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
open Ejection.Cycle (labels masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}
open Ejection
open Enclosures hiding Point point
variable {p : Problem}
open Ejection.Cycle (energy)

/-- Arbitrarily late physical contacts of bodies two and three. The
function representing the motion carries no information outside D. -/
def Returns (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ᶠ t in atTop, t ∈ D ∧ lengthAt f t = 0

/-- Arbitrarily late contacts, with no preassigned labels. -/
def Collisions (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ᶠ t in atTop, t ∈ D ∧ ¬Sundman.ordinary (f t)

lemma labels_split (f : ℝ → Triple3) (t : ℝ) :
    ¬Sundman.ordinary (f t) ↔ lengthAt f t = 0 ∨
      lengthAt (Ejection.Cycle.next f) t = 0 ∨
      lengthAt (Ejection.Cycle.next (Ejection.Cycle.next f)) t = 0 := by
  rw [ordinary_edges]
  simp only [lengthAt,Detection.innerRadius,pair,Ejection.Cycle.next,labels,norm_eq_zero,ne_eq]
  tauto

theorem collisions_split :
    Collisions D f ↔ Returns D f ∨ Returns D (Ejection.Cycle.next f) ∨
      Returns D (Ejection.Cycle.next (Ejection.Cycle.next f)) := by
  simp only [Collisions,labels_split,and_or_left,frequently_or_distrib,Returns]

lemma Returns.contacts (h : Returns D f) : Contacts f :=
  h.mono fun _ ht => ht.2

lemma Returns.full (h : Returns D f) (H : Flight M e D f) : Ici 0 ⊆ D := by
  intro u hu
  obtain ⟨t,⟨ht,_⟩,htu⟩ := (h.and_eventually (eventually_ge_atTop u)).exists
  exact H.interval.Icc_subset H.origin ht ⟨hu,htu⟩

lemma Returns.outcome (h : Returns D f) (H : MaximalFlight M Q V D f)
    (he : 0 ≤ M.energyOf Q V) : Outcome D f :=
  Forward.escape ⟨journey H,h.full H.flight,he⟩ h.contacts

theorem returns_at_launch (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (he : 0 ≤ M.energyOf Q V) :
    Returns D f ↔ RepeatTest M Q V ∧ Outcome D f := by
  constructor
  · intro h
    have hd := h.outcome H he
    exact ⟨(initial H hd ho).mp h.contacts,hd⟩
  rintro ⟨hs,hd⟩
  have hc := (initial H hd ho).mpr hs
  exact (hc.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun _ h =>
    ⟨complete_future H hd.1 h.2,h.1⟩

theorem returns_at_integer (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (he : 0 ≤ M.energyOf Q V) :
    Returns D f ↔ RepeatTest M Q V ∧ ∃ n : ℕ, (n:ℝ) ∈ D ∧
      BoundedPair.Signal M (M.energyOf Q V) f n := by
  rw [returns_at_launch H ho he,BoundedPair.integer_iff (journey H)]

end Tidal.LongRange

end ThreeBody.Space
