module

public import ThreeBody.SpaceRarityDegree

/-! # A degree ten equation with a quartic parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Polynomial Turning
open Polynomial (X)

lemma Size.enough {p : ℝ[X][X]} {a b c d : ℕ} (h : Size p a b)
    (h₁ : a≤c) (h₂ : b≤d) : Size p c d :=
  ⟨h.total.le h₁,h.single.trans h₂⟩

/-- Bounds follow from the displayed products without expanding them. -/
local macro "bound_rows" : tactic => `(tactic|
  (apply Size.enough
   · repeat' first
       | apply Size.add
       | apply Size.sub
       | apply Size.mul
       | apply Size.pow
       | apply Size.neg
       | assumption
       | exact Size.first
       | exact Size.second
       | exact Size.one
       | exact Size.numeral _
       | exact Size.scalar _
   · decide
   · decide))

def primary (k : ℝ) : ℝ[X][X] := norm (C (C k)) (C Polynomial.X) 1 Polynomial.X 1

lemma det_size (k : ℝ) : Size (det (C (C k)) (C Polynomial.X) 1) 3 0 := by
  unfold det
  bound_rows

lemma wide_size (k : ℝ) :
    Size (wide (C (C k)) (C Polynomial.X) 1 Polynomial.X 1) 3 1 := by
  unfold wide
  bound_rows

lemma thin_size (k : ℝ) :
    Size (thin (C (C k)) (C Polynomial.X) 1 Polynomial.X 1) 2 1 := by
  unfold thin
  bound_rows

lemma primary_size (k : ℝ) : Size (primary k) 10 4 := by
  have := det_size k
  have hw := wide_size k
  have ht := thin_size k
  unfold primary norm
  bound_rows

def sweep (k : ℝ) : ℝ[X][X] := moving (C (C k)) (C Polynomial.X) 1 Polynomial.X 1
def steady (k : ℝ) : ℝ[X][X] := quiet (C (C k)) (C Polynomial.X) 1 Polynomial.X 1

lemma sweep_size (k : ℝ) : Size (sweep k) 8 2 := by
  have := det_size k
  have hw := wide_size k
  have ht := thin_size k
  dsimp only [sweep,moving,row4,row5,row6,row7]
  bound_rows

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma steady_size (k : ℝ) : Size (steady k) 12 3 := by
  have := det_size k
  have hw := wide_size k
  have ht := thin_size k
  dsimp only [steady,quiet,row8]
  bound_rows

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
