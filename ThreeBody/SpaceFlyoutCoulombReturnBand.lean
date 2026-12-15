module

public import ThreeBody.SpaceFlyoutCoulombThreshold
public import ThreeBody.SpaceFlyoutCoulombTwin

/-! # One bounded subsequence forces the same pair to remain bounded -/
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

/-- The dates of visits to some fixed, finite separation are unbounded. -/
def Visits (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ b : ℝ, ∃ᶠ t in atTop, t ∈ D ∧ lengthAt f t ≤ b

lemma Visits.full (h : Visits D f) (H : Flight M e D f) : Ici 0 ⊆ D := by
  obtain ⟨b,hb⟩ := h
  intro t ht
  obtain ⟨s,⟨hs,_⟩,hst⟩ := (hb.and_eventually (eventually_ge_atTop t)).exists
  exact H.interval.Icc_subset H.origin hs ⟨ht,hst⟩

lemma Visits.pins (h : Visits D f) (j : Forward M e D f) :
    Tendsto (Forward.score M e f) atTop atTop ∧ Forward.Core M f := by
  obtain ⟨b,hb⟩ := h
  have hf : Tendsto (Forward.score M e f) atTop atTop := by
    by_contra hn
    exact hb (((j.large hn).eventually (eventually_gt_atTop b)).mono
      fun _ ht h => ht.not_ge h.2)
  refine ⟨hf,j.persists hf ?_⟩
  have ht := (j.unbounded.const_mul_atTop (Forward.gap_pos M)).eventually (eventually_gt_atTop b)
  exact (hb.and_eventually ht).mono fun _ h => h.1.2.trans_lt h.2

theorem visits_iff (H : Ejection.Journey M e D f) (he : 0 ≤ e) :
    Visits D f ↔ Outcome D f := by
  constructor
  · intro hv
    have j : Forward M e D f := ⟨H,hv.full H.toFlight,he⟩
    obtain ⟨hf,hc⟩ := hv.pins j
    rcases he.eq_or_lt with h|h
    · exact j.zero_tight h.symm hf hc
    obtain ⟨b,hb⟩ := hv
    exact (returns_iff H.toFlight (j.tight h hc)).mp ⟨b,hb.mono fun _ ht => ht.2⟩
  rintro ⟨⟨T,_,_,h,_⟩,s,b,_,hb⟩
  refine ⟨b,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop s] with t ht hs
  exact ⟨h ht,hb t hs⟩

theorem visits_search (hp : p.Valid) (H : p.Flight hp D f) (he : Nonnegative p hp) :
    Visits D f ↔ ∃ n, Enclosures.Partition.search p n = true := by
  rw [visits_iff (journey H) he]
  constructor
  · exact fun h => ((Enclosures.Partition.finds hp H).mp h).exists
  rintro ⟨n,hn⟩
  obtain ⟨_,h⟩ := Enclosures.Partition.search_sound hn
  exact h _ _ H

theorem Forward.unvisited (j : Forward M e D f) (hn : ¬ Outcome D f) :
    Tendsto (lengthAt f) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  by_contra! hh
  refine hn ((visits_iff j.law j.energy).mp ⟨b,?_⟩)
  exact (hh.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun _ h =>
    ⟨j.here h.2,h.1.le⟩

end Tidal.LongRange

end ThreeBody.Space
