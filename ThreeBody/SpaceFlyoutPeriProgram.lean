module

public import ThreeBody.SpaceFlyoutPeriGuess

/-! # Total construction and a checked fast path for dyadic intervals -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
open Search (noise)
open Wave.Numerical Enclosures
namespace Demand
variable {w : Query} {V : Budget} {i : ℤ}

def Guess.workLeft (u : Guess) (b : ℕ) : ℕ := (b+8+6-u.bits)/7

/-- Total method. If the initial expansion is insufficient or unavailable,
the signed inverse algorithm supplies the missing digits. -/
def design (w : Query) (b : ℕ) (V : Budget) : Option ℤ :=
  if h₀ : w.valid = true ∧ 8 ≤ b then
    let u := seed w V (b+8)
    some (numerator b (u.advance (dial w h₀.1) (u.workLeft b)))
  else none

/-- Return immediately if the requested expansion failed to supply enough bits.
This avoids a potentially expensive call to the general algorithm. -/
def fast (w : Query) (b : ℕ) (V : Budget) : Option ℤ :=
  if w.valid = true ∧ 8 ≤ b then
    let u := seed w V (b+8)
    if u.workLeft b = 0 then some (numerator b u.value) else none
  else none

theorem complete (hw : w.valid = true) (hb : 8 ≤ b) (V : Budget) :
    ∃ i, design w b V = some i := by
  simp [design,hw,hb]

theorem sound (h₀ : design w b V = some i) : w.valid = true ∧ 8 ≤ b ∧ Certified w b i := by
  unfold design at h₀
  split at h₀
  next hh =>
    let u := seed w V (b+8)
    have hu : u.covers (curve hh.1).tuned := seed_ok hh.1 V (b+8)
    have hi := Option.some.inj h₀
    rw [← hi]
    refine ⟨hh.1,hh.2,of_close hh.1 hh.2 ?_⟩
    rw [abs_sub_comm]
    refine (Guess.advance_ok (dial_ok hh.1) (curve hh.1).aims hu (u.workLeft b)).trans ?_
    apply Search.noise_decreases
    unfold Guess.workLeft
    omega
  next => contradiction

theorem domain (w : Query) (b : ℕ) (V : Budget) :
    (∃ i, design w b V = some i) ↔ w.valid = true ∧ 8 ≤ b := by
  constructor
  · rintro ⟨i,h₀⟩
    exact ⟨(sound h₀).1,(sound h₀).2.1⟩
  · rintro ⟨hw,hb⟩
    exact complete hw hb V

theorem fast_eq (h₀ : fast w b V = some i) : design w b V = some i := by
  unfold fast at h₀
  split at h₀
  next hh =>
    dsimp only at h₀
    split at h₀
    next hu =>
      simp only [design,dite_eq_left hh,hu,Guess.advance]
      exact h₀
    next => contradiction
  next => contradiction

theorem fast_ok (h₀ : fast w b V = some i) : Certified w b i := (sound (fast_eq h₀)).2.2

theorem five (h₀ : design w b V = some i) (j : ℤ) (hj : |j-i| ≤ 2) :
    let k := (j:ℝ)*(noise (b+8):ℝ)
    asks w (schedule w k) k ∧ Guaranteed (schedule w k) k (noise b:ℝ) :=
  (sound h₀).2.2 _ (Band.grid hj)

end Demand

end Tidal.Shooting.Depth

end ThreeBody.Space
