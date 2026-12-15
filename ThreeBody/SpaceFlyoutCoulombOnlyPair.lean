module

public import ThreeBody.SpaceFlyoutCoulombRecurrence

/-! # If contacts persist then exactly one pair accounts for all late contacts -/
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

lemma late_on_ray (h : Collisions D f) (H : Flight M e D f) : Ici 0 ⊆ D := by
  intro u hu
  obtain ⟨t,⟨ht,_⟩,htu⟩ := (h.and_eventually (eventually_ge_atTop u)).exists
  exact H.interval.Icc_subset H.origin ht ⟨hu,htu⟩

theorem collisions_iff (H : MaximalFlight M Q V D f) :
    Collisions D f ↔ Ici 0 ⊆ D ∧ (shocks f).Infinite := by
  constructor
  · intro h
    refine ⟨late_on_ray h H.flight,fun hfin => ?_⟩
    obtain ⟨w,hw⟩ := hfin.bddAbove
    obtain ⟨t,⟨_,ho⟩,ht,hp⟩ := (h.and_eventually
      ((eventually_gt_atTop w).and (eventually_ge_atTop (0:ℝ)))).exists
    exact ht.not_ge (hw (show t ∈ shocks f from ⟨hp,ho⟩))
  rintro ⟨hd,hi⟩ h
  apply hi (shocks_finite H hd _)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht hp
  exact by_contradiction fun hn => ht ⟨hd hp,hn⟩

open Ejection.Cycle (next)

lemma excludes_others (h : Ejected D f) :
    ∀ᶠ t in atTop, 0 < lengthAt (Ejection.Cycle.next f) t ∧
      0 < lengthAt (Ejection.Cycle.next (Ejection.Cycle.next f)) t := by
  obtain ⟨T,c,hc,_,h⟩ := h
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with t ht hp
  have hh := lt_of_lt_of_le (mul_pos hc hp) (h t ht)
  change 0 < ‖(f t).1-(f t).2.2‖ ∧ 0 < ‖(f t).2.1-(f t).1‖
  rw [norm_sub_rev (f t).1]
  exact (lt_min_iff.mp hh).symm

lemma Returns.unique (h : Returns D f) (H : MaximalFlight M Q V D f)
    (he : 0 ≤ M.energyOf Q V) :
    ¬Returns D (Ejection.Cycle.next f) ∧
      ¬Returns D (Ejection.Cycle.next (Ejection.Cycle.next f)) := by
  have hh := excludes_others (h.outcome H he).1
  exact ⟨fun h₁ => h₁.contacts (hh.mono fun _ ht => ht.1.ne'),
    fun h₂ => h₂.contacts (hh.mono fun _ ht => ht.2.ne')⟩

/-- A single exact all-time symmetry determines every sufficiently late collision. -/
theorem Returns.symmetric (h : Returns D f) (H : MaximalFlight M Q V D f)
    (he : 0 ≤ M.energyOf Q V) : Pattern M D f :=
  (global_iff (journey H) (h.outcome H he)).mp h.contacts

end Tidal.LongRange

end ThreeBody.Space
