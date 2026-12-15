module

public import ThreeBody.SpaceFlyoutStepsSlots

/-! # An exact test for the globally closest physical pass -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Pass
variable {u v w : Pass} (g : Curve φ)

variable (F : Sweep (φ k) k)

lemma after_cut (h : n < m) : tie g (atIndex n) (atIndex m) ≤ cut g n := by
  rcases (show n+1 ≤ m from h).eq_or_lt with he|he
  · rw [←he]; exact le_rfl
  exact (tie_later g (atIndex n) (show Before (atIndex (n+1)) (atIndex m) from he)).le

lemma before_cut (h : m ≤ n) : cut g n ≤ tie g (atIndex m) (atIndex (n+1)) := by
  rcases h.eq_or_lt with he|he
  · rw [he]; exact le_rfl
  rw [cut,tie_symm g (atIndex m),tie_symm g (atIndex n)]
  exact (tie_later g (atIndex (n+1)) (show Before (atIndex m) (atIndex n) from he)).le

/-- Physical time is unbounded and the dates are the entire list of
positive-time minima. A neighboring comparison on either side suffices. -/
def Closest {p k : ℝ} (F : Sweep p k) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ u ≥ 0, lengthAt F.f t ≤ lengthAt F.f u

theorem at_date (n : ℕ) : Closest F (F.date n) ↔ Slot g k n := by
  constructor
  · intro H
    constructor
    · have hn := H.2 _ (F.date_pos (n+1)).le
      exact le_of_not_gt (fun h => hn.not_gt ((exchange g
        (show Before (atIndex n) (atIndex (n+1)) from Nat.lt_succ_self n) F).2.2.mpr h))
    intro m h
    subst n
    have hm := H.2 _ (F.date_pos m).le
    exact le_of_not_gt (fun h => hm.not_gt ((exchange g
      (show Before (atIndex m) (atIndex (m+1)) from Nat.lt_succ_self m) F).1.mpr h))
  intro H
  refine ⟨(F.date_pos n).le,fun _ ht => F.minimize ?_ ?_ ht⟩
  · exact ((F.peri n).short.2).trans (by norm_num)
  intro m
  rcases lt_trichotomy n m with h|h|h
  · apply le_of_not_gt
    intro hh
    exact ((exchange g (show Before (atIndex n) (atIndex m) from h) F).2.2.mp hh).not_ge
      ((after_cut g h).trans H.1)
  · rw [h]
  cases n with
  | zero => omega
  | succ l =>
    apply le_of_not_gt
    intro hh
    exact ((exchange g (show Before (atIndex m) (atIndex (l+1)) from h) F).1.mp hh).not_ge
      ((H.2 l rfl).trans (before_cut g (by omega : m ≤ l)))

theorem closest_iff : Closest F t ↔ ∃ n, t = F.date n ∧ Slot g k n := by
  constructor
  · intro hh
    have ht : 0 < t := hh.1.lt_of_ne (by
      rintro rfl
      have hu := hh.2 _ (F.date_pos 0).le
      rw [F.release] at hu
      linarith only [hu,(F.peri 0).short.2])
    have hm : IsLocalMin (lengthAt F.f) t :=
      (eventually_ge_nhds ht).mono fun u h => hh.2 u h
    obtain ⟨n,rfl⟩ := (F.all_dates ht).mp hm
    exact ⟨n,rfl,(at_date g F n).mp hh⟩
  rintro ⟨n,rfl,h⟩
  exact (at_date g F n).mpr h

end Tidal.Shooting.Steps

end ThreeBody.Space
