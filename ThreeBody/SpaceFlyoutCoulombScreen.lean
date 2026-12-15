module

public import ThreeBody.SpaceFlyoutCoulombAnyInput
public import ThreeBody.SpatialRadialVerdict

/-! # A launch-only filter and complete search in the nonnegative case -/
@[expose] public section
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

/-- A successful quick test for any of the labels settles the question.
If all symmetries fail, nonnegative energy suffices by itself. -/
def screen (p : Problem) (n : ℕ) : Option Bool :=
  (quick p n).orElse fun _ =>
  (quick (relabel p) n).orElse fun _ =>
  (quick (relabel (relabel p)) n).orElse fun _ =>
    if hp : p.Valid then
      if (p.parameters hp).energy p.X p.V ≠ .lt ∧ possible p = false then some false
      else none
    else none

theorem collisions_cycle :
    Collisions D (Ejection.Cycle.next f) ↔ Collisions D f := by
  simp only [Collisions,Ejection.Cycle.next,Ejection.Cycle.ordinary]

lemma immediate_sound {b : Bool} (hp : p.Valid) (H : p.Flight hp D f)
    (hh : quick p n = some b) : Collisions D f ↔ b = true := by
  obtain ⟨_,hb⟩ := quick_sound hh
  obtain ⟨ha,hb⟩ := hb D f H
  rw [collisions_iff H]
  have hd := complete_future H ha.1
  cases b with
  | true => exact iff_of_true ⟨hd,Contacts.infinite hb⟩ rfl
  | false => exact iff_of_false (fun h => h.2 (shocks_finite H hd hb)) (by decide)

theorem screen_sound {b : Bool} (hp : p.Valid) (H : p.Flight hp D f)
    (hh : screen p n = some b) : Collisions D f ↔ b = true := by
  unfold screen at hh
  cases h₁ : quick p n with
  | some b₁ =>
    rw [h₁] at hh
    obtain rfl := Option.some.inj hh
    exact immediate_sound hp H h₁
  | none =>
    rw [h₁] at hh
    cases h₂ : quick (relabel p) n with
    | some b₂ =>
      rw [h₂] at hh
      obtain rfl := Option.some.inj hh
      rw [←collisions_cycle]
      exact immediate_sound _ (relabel_flight _ H) h₂
    | none =>
      rw [h₂] at hh
      cases h₃ : quick (relabel (relabel p)) n with
      | some b₃ =>
        rw [h₃] at hh
        obtain rfl := Option.some.inj hh
        rw [←collisions_cycle,←collisions_cycle]
        exact immediate_sound _ (relabel_flight _ (relabel_flight _ H)) h₃
      | none =>
        simp only [h₃,Option.orElse,dite_eq_left hp] at hh
        split at hh
        next h =>
          obtain rfl := Option.some.inj hh
          have he : Nonnegative p hp := le_of_not_gt (mt (p.energy_sign hp).mpr h.1)
          exact iff_of_false (veto hp H he h.2) (by decide)
        contradiction

/-- A positive answer needs just one finite stage, possibly beyond
what can be recognized at launch. -/
def findCollisions (p : Problem) (n : ℕ) : Bool :=
  if hp : p.Valid then
    decide ((p.parameters hp).energy p.X p.V ≠ .lt) &&
    match screen p n with
    | some b => b
    | none => testAll p n
  else false

theorem found_iff (hp : p.Valid) (H : p.Flight hp D f) :
    (∃ n, findCollisions p n = true) ↔ Nonnegative p hp ∧ Collisions D f := by
  simp only [findCollisions,dite_eq_left hp,Bool.and_eq_true,decide_eq_true_eq,
    exists_and_left,Ne,p.energy_sign hp,not_lt]
  apply and_congr_right
  intro he
  change Nonnegative p hp at he
  constructor
  · rintro ⟨n,h⟩
    split at h
    next h₁ => exact (screen_sound hp H h₁).mpr h
    next => exact (test_iff hp H he).mp ⟨n,h⟩
  intro hc
  obtain ⟨n,hn⟩ := (test_iff hp H he).mpr hc
  refine ⟨n,?_⟩
  split
  next h₁ => exact (screen_sound hp H h₁).mp hc
  exact hn

end Tidal.LongRange

end ThreeBody.Space
