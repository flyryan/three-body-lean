module

public import ThreeBody.SpaceFlyoutStepsPosition

/-! # Numbering the closest pass by ordered thresholds -/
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

def cut (g : Curve φ) (n : ℕ) := tie g (atIndex n) (atIndex (n+1))

theorem interlace (n : ℕ) : g.contact (n+1) < cut g n ∧ cut g n < g.contact n := by
  rw [←nth_center,←nth_center]
  exact tie_between g (show Before (atIndex n) (atIndex (n+1)) from Nat.lt_succ_self n)

theorem descending : StrictAnti (cut g) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (interlace g (n+1)).2.trans (interlace g n).1

theorem accumulating : Tendsto (cut g) atTop (𝓝 g.tuned) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g.accumulates.comp (tendsto_add_atTop_nat 1)) g.accumulates
    (fun n => (interlace g n).1.le) (fun n => (interlace g n).2.le)

/-- At the common boundary, both adjacent indices qualify. -/
def Slot (g : Curve φ) (k : ℝ) (n : ℕ) : Prop :=
  cut g n ≤ k ∧ ∀ m, n = m+1 → k ≤ cut g m

lemma slot_zero : Slot g k 0 ↔ cut g 0 ≤ k := by simp [Slot]

lemma slot_succ : Slot g k (n+1) ↔ k ∈ Icc (cut g (n+1)) (cut g n) := by simp [Slot]

lemma slot_iff : (∃ n, Slot g k n) ↔ g.tuned < k := by
  constructor
  · rintro ⟨n,h⟩
    exact ((g.above (n+1)).trans (interlace g n).1).trans_le h.1
  intro hh
  have he : ∃ n, cut g n < k := ((accumulating g).eventually (gt_mem_nhds hh)).exists
  refine ⟨Nat.find he,(Nat.find_spec he).le,?_⟩
  intro m h
  exact le_of_not_gt (Nat.find_min he (by omega : m < Nat.find he))

lemma slot_pair (hm : Slot g k m) (hn : Slot g k n) (h : m < n) :
    n = m+1 ∧ k = cut g m := by
  cases n with
  | zero => omega
  | succ l =>
    have hs := hn.2 l rfl
    have hh := (descending g).le_iff_ge.mp (hm.1.trans hs)
    obtain rfl : l = m := by omega
    exact ⟨rfl,le_antisymm hs hm.1⟩

lemma slot_at (n : ℕ) : Slot g (cut g n) m ↔ m = n ∨ m = n+1 := by
  constructor
  · intro H
    have hu := (descending g).le_iff_ge.mp H.1
    cases m with
    | zero => omega
    | succ l =>
      have hm := (descending g).le_iff_ge.mp (H.2 l rfl)
      omega
  rintro (rfl|rfl)
  · exact ⟨le_rfl,fun l he => (descending g).antitone (by omega)⟩
  exact (slot_succ g).mpr ⟨(descending g (Nat.lt_succ_self n)).le,le_rfl⟩

end Tidal.Shooting.Steps

end ThreeBody.Space
