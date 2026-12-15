module

public import ThreeBody.SpaceFlyoutPreciseOutcomes

/-! # Executable rational locations for the 22 late pass candidates -/
@[expose] public section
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
namespace Lookup

def entries : List ℕ := List.range' 19629 22

def datum (n : ℕ) : ℚ :=
  let u : ℚ := 993981891/10^9
  let R : ℚ := 3117652/100 + 15615/10000*((n:ℚ)-19639)
  9/20/u*((1-(2/u^2)/R)/R^2)-180361783139/10^17

def cost (x : ℚ) (n : ℕ) : ℚ := |x-datum n|

def pick (x : ℚ) : List ℕ → ℕ
  | [] => 19629
  | i::l =>
    let j := pick x l
    if cost x i ≤ cost x j then i else j

def candidate (x : ℚ) : ℕ := pick x entries

lemma entries_ok : n ∈ entries ↔ n ∈ contenders := by
  rw [entries,List.mem_range',contenders,mem_Icc]
  simp only [one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  exact fun h => ⟨n-19629,by omega,by omega⟩

lemma datum_ok (n : ℕ) : (datum n:ℝ) = estimate n := by
  unfold datum estimate reserve cruise center offset
  dsimp only
  push_cast
  rfl

lemma cost_ok (x : ℚ) (n : ℕ) : (cost x n : ℝ) = score (x:ℝ) n := by
  rw [cost, Rat.cast_abs,Rat.cast_sub,datum_ok]
  rfl

lemma member (x : ℚ) (l : List ℕ) : pick x l = 19629 ∨ pick x l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons i l ih =>
    simp only [pick,List.mem_cons]
    split
    · exact Or.inr (Or.inl rfl)
    rcases ih with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr h)

lemma cheapest (x : ℚ) (l : List ℕ) (hn : n ∈ l) : cost x (pick x l) ≤ cost x n := by
  induction l with
  | nil => simp at hn
  | cons i l ih =>
    simp only [pick]
    split
    · rename_i h
      rcases List.mem_cons.mp hn with rfl|h'
      · exact le_rfl
      exact h.trans (ih h')
    rename_i h
    rcases List.mem_cons.mp hn with rfl|h'
    · exact (not_le.mp h).le
    exact ih h'

theorem candidate_ok (x : ℚ) : Best (x:ℝ) (candidate x) := by
  unfold candidate
  constructor
  · rcases member x entries with he|he
    · rw [he]
      exact ⟨le_rfl,by decide⟩
    exact entries_ok.mp he
  intro n hn
  rw [←cost_ok,←cost_ok]
  exact_mod_cast cheapest x _ (entries_ok.mpr hn)

end Lookup

end Tidal.Shooting.Precise

end ThreeBody.Space
