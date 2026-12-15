module

public import ThreeBody.SpaceFlyoutPreciseTable

/-! # Rational predictor with an allowance for uncertain input velocity -/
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
open _root_.ThreeBody.Space.Tidal.Shooting.Steps
namespace Lookup
variable {X Δ : ℚ} {τ : ℕ → ℝ}
structure Output where
  lo : ℚ
  hi : ℚ
  passes : List ℕ
  deriving Repr, DecidableEq

def issue (X Δ : ℚ) : Output :=
  let v := cost X (candidate X)
  let e := 91/10^17+Δ
  ⟨(max 0 (v-e))^2/4, (v+e)^2/4, entries.filter (fun n => decide (cost X n ≤ v+2*e))⟩

/-- Refuse to extrapolate beyond the verified rectangle. -/
def lookup (X Δ : ℚ) : Option Output :=
  if 0 ≤ Δ ∧ -(18031526/10^13) ≤ X-Δ ∧ X+Δ ≤ -(18031516/10^13) then
    some (issue X Δ)
  else none

def dates (n : ℕ) : ℚ × ℚ :=
  (1570796296/10^9*((n:ℚ)+1/2),1570796358/10^9*((n:ℚ)+1/2))

lemma domain {o : Output} (hf : lookup X Δ = some o) (hk : |k-X| ≤ (Δ:ℝ)) :
    k ∈ zone ∧ issue X Δ = o := by
  unfold lookup at hf
  split at hf
  · rename_i h
    have h₁ : -(18031526/10^13) ≤ (X:ℝ)-Δ := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.1
    have h₂ : (X:ℝ)+Δ ≤ -(18031516/10^13) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.2
    have he := abs_le.mp hk
    refine ⟨?_,Option.some.inj hf⟩
    unfold zone launchLow launchHigh
    constructor <;> linarith only [h₁,h₂,he.1,he.2]
  contradiction

lemma dates_ok (n : ℕ) :
    ((dates n).1:ℝ) = 1570796296/10^9*((n:ℝ)+1/2) ∧
    ((dates n).2:ℝ) = 1570796358/10^9*((n:ℝ)+1/2) := by
  unfold dates
  dsimp only
  push_cast
  exact ⟨rfl,rfl⟩

lemma passes_ok :
    n ∈ (issue X Δ).passes ↔ n ∈ contenders ∧
    score X n ≤ score X (candidate X)+2*(margin+Δ) := by
  simp only [issue,List.mem_filter,decide_eq_true_eq,entries_ok]
  rw [←Rat.cast_le (K:=ℝ)]
  unfold margin
  push_cast
  rw [cost_ok,cost_ok]

lemma lo_ok :
    ((issue X Δ).lo:ℝ) = (max 0 (score X (candidate X)-(margin+Δ)))^2/4 := by
  unfold issue margin
  dsimp only
  push_cast
  rw [cost_ok]

lemma hi_ok :
    ((issue X Δ).hi:ℝ) = (score X (candidate X)+(margin+Δ))^2/4 := by
  unfold issue margin
  dsimp only
  push_cast
  rw [cost_ok]

end Lookup

end Tidal.Shooting.Precise

end ThreeBody.Space
