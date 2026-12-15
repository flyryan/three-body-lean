module

public import ThreeBody.SpaceFlyoutCoulombOutbound

/-! # Infinitely many encounters during linear escape characterized at launch -/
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
open RadialPhase (instant outside)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity dilation radial effect)
open Ejection (Ejected)
variable {h u : ℝ}

theorem returns_iff (H : Flight M e D f) (h : Ejected D f) :
    (∃ b : ℝ, ∃ᶠ t in atTop, lengthAt f t ≤ b) ↔ Outcome D f := by
  constructor
  · rintro ⟨b,hb⟩
    by_contra hn
    exact hb (((unbound H h hn).2.1.eventually (eventually_gt_atTop b)).mono
      fun _ hh => hh.not_ge)
  rintro ⟨_,T,B,_,hb⟩
  exact ⟨B,(eventually_atTop.2 ⟨T,hb⟩).frequently⟩

theorem infinite_iff (H : MaximalFlight M Q V D f) (h : Ejected D f)
    (ho : Sundman.ordinary Q) :
    (shocks f).Infinite ↔ Outcome D f ∧ RepeatTest M Q V := by
  refine ⟨fun hi => ?_,fun ⟨hb,hr⟩ => ((initial H hb ho).mpr hr).infinite⟩
  have hf := complete_future H h
  have hb : Outcome D f := by
    by_contra hn
    exact hi (shocks_finite H hf (unbound H.flight h hn).2.2)
  refine ⟨hb,?_⟩
  by_contra hn
  exact hi (shocks_finite H hf (initial_apart H hb ho hn))

theorem infinite_start (H : MaximalFlight M Q V D f) (h : Ejected D f)
    (ho : Sundman.ordinary Q) (he : M.energyOf Q V ≤ 0) :
    (shocks f).Infinite ↔ RepeatTest M Q V := by
  rw [infinite_iff H h ho,and_iff_right ((nonpositive_iff H.flight he).mp h)]

theorem infinite_recurs (H : MaximalFlight M Q V D f) (h : Ejected D f)
    (ho : Sundman.ordinary Q) :
    (shocks f).Infinite ↔ Contacts f := by
  refine ⟨fun hi => ?_,Contacts.infinite⟩
  obtain ⟨hb,hr⟩ := (infinite_iff H h ho).mp hi
  exact (initial H hb ho).mpr hr

theorem infinite_snapshot (H : MaximalFlight M Q V D f) (h : Ejected D f)
    (ho : Sundman.ordinary Q) :
    (shocks f).Infinite ↔ RepeatTest M Q V ∧
      ∃ n : ℕ, (n:ℝ) ∈ D ∧ BoundedPair.Signal M (M.energyOf Q V) f n := by
  rw [infinite_iff H h ho,←BoundedPair.integer_iff (Ejection.journey H),and_comm]

open Enclosures
variable {p : Problem}

theorem infinite_search (hp : p.Valid) (H : p.Flight hp D f) :
    (∃ n, classify p n = some true) ↔ Ejected D f ∧ (shocks f).Infinite := by
  rw [classify_iff hp H]
  constructor
  · exact fun ⟨h,hc⟩ => ⟨h.1,Contacts.infinite hc⟩
  rintro ⟨h,hi⟩
  have ho : Sundman.ordinary (Search.realize p.X) := by
    rw [←fromTrio_ok]
    exact p.ordinary hp
  have hc := (infinite_recurs H h ho).mp hi
  exact ⟨contacts_bounded (p.as_input hp H).flight h hc,hc⟩

end Tidal.LongRange

end ThreeBody.Space
