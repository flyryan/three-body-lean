module

public import ThreeBody.SpaceFlyoutPeriProgram

/-! # An executable bound on the first guaranteed close pass -/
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

/-- A sufficient zero-based pass index for the upper bound on separation. -/
def cutoff (b : ℕ) : ℕ := Nat.sqrt (30720 * 2^b)

theorem cutoff_ok (hn : cutoff b ≤ n) :
    30720 ≤ (noise b:ℝ)*((n:ℝ)+1)^2 := by
  have h₀ : 30720 * 2^b < (n+1)*(n+1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_of_le hn)
  have h₁ : (30720:ℝ) * 2^b < ((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast h₀
  rw [noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,div_pow,one_pow,
    div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),sq]
  exact h₁.le

/-- Every positive-time minimum after the stated index has the prescribed
accuracy. The index and the all-time lower bound are uniform over the band. -/
theorem Precision.count (P : Precision p k (noise b:ℝ) D f) :
    ∃ τ : ℕ → ℝ, StrictMono τ ∧ Tendsto τ atTop atTop ∧
      (∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n) ∧
      (∀ n : ℕ, τ n ∈ Icc (((n:ℝ)+1)/4) (6*((n:ℝ)+1))) ∧
      ∀ n ≥ cutoff b, 24/25*(noise b:ℝ)^2 < lengthAt f (τ n) ∧
        lengthAt f (τ n) < 26/25*(noise b:ℝ)^2 := by
  obtain ⟨τ,h₁,h₂,h₃,h₄,h₅⟩ := P.passes
  refine ⟨τ,h₁,h₂,h₃,fun m => (h₄ m).1,?_⟩
  intro i hi
  have ht : 0 ≤ τ i := le_trans (by positivity) (h₄ i).1.1
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := P.escape _ ht
  exact ⟨hh,h₅ i (cutoff_ok hi)⟩

/-- This choice of time bound does not require observing the pass number. -/
theorem Precision.after (P : Precision p k (noise b:ℝ) D f)
    (ht : 6*(cutoff b:ℝ) < t) (hl : IsLocalMin (lengthAt f) t) :
    24/25*(noise b:ℝ)^2 < lengthAt f t ∧ lengthAt f t < 26/25*(noise b:ℝ)^2 := by
  obtain ⟨τ,_,_,h₃,h₄,h₅⟩ := P.count
  obtain ⟨i,rfl⟩ := (h₃ t (lt_of_le_of_lt (by positivity) ht)).mp hl
  apply h₅
  by_contra! h₀
  have hs : (i:ℝ)+1 ≤ (cutoff b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h₀
  linarith only [hs,(h₄ i).2,ht]

end Tidal.Shooting.Depth

end ThreeBody.Space
