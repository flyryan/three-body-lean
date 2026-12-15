module

public import ThreeBody.SpaceFlyoutFinder

/-! # Exposing the first refinement step of a positive reciprocal -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Depart

open Detect (positive positive_sound positive_eventual sqN val_square look vec_look)
open Tidal.Ejection (Ejected Report Signal Journey journey)

variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System} {m n : ℕ}

/-- For reduction in the proof kernel, expose the first test in the
precision search before falling back to the ordinary search. -/
def firstTry (v : Number) (h : Positive v.data) : Name := fun n =>
  if 0 < lower (v.data n) then
    span (quotient n n (upper (v.data n))) (quotient n n (lower (v.data n))+1)
  else Enclosures.reciprocal v h n

lemma firstTry_eq (v : Number) (h : Positive v.data) :
    firstTry v h = Enclosures.reciprocal v h := by
  funext n
  unfold firstTry
  split
  next h₀ =>
    have hm : Nat.find (higher h n) = 0 := Nat.eq_zero_of_le_zero
      (Nat.find_min' (higher h n) (m:=0) (by simpa only [Nat.add_zero] using h₀))
    have h₁ : safeLevel v h n = n := by rw [safeLevel,hm,Nat.add_zero]
    simp only [Enclosures.reciprocal,h₁]
  rfl

def readyRecip (v : Number) (h : 0 < v.val) : Number where
  data := firstTry v (v.rep.positive_iff.mpr h)
  valid := by rw [firstTry_eq]; exact (v.recip h).valid

lemma recip_ready (v : Number) (h : 0 < v.val) : v.recip h = readyRecip v h := by
  simp only [Number.recip,Number.inverse,readyRecip,firstTry_eq]

end Depart
end Enclosures

end ThreeBody.Space
