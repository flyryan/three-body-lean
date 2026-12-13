module

public import ThreeBody.SpaceArithCircuitPlan

/-! # One new Taylor row by a single shared convolution pass -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

open Polynomial
variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}
  {n m i j k : ℕ}

/-- At stage n, columns 0 through n-1 of all instructions have been
computed. The state itself has one more coefficient, of order n. -/
structure Stage (α : Type) where
  history : History α
  state : Array (Row α)

def first (a : Row α) : Stage α := ⟨#[],#[a]⟩

def combineRow (A : Ops α) (d : α) (n : ℕ) (prev rhs : Row α) : Row α :=
  let lag := A.scaleRow (A.literal (n-1:ℕ)) prev
  A.scaleRow (A.literal ((n:ℚ)+1)⁻¹) (A.addRow lag (A.scaleRow d rhs))

def advance (c : Plan) (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) (t : Stage α) :
    Stage α :=
  let z := t.state.getD n a
  let h := sweep A P (output z) n t.history c.instructions
  let next := combineRow A P.delta n (t.state.getD (n-1) a) (c.outputRow A h n)
  ⟨h,t.state.push next⟩

structure Matches (c : Plan) (A : Ops α) (Rel : α → ℝ → Prop) (M : Masses)
    (e δ : ℝ) (x : Sphere) (a : Row α) (n : ℕ) (t : Stage α) : Prop where
  size : t.state.size = n+1
  state : ∀ k ≤ n, RelRow Rel (t.state.getD k a) (seriesTerm M e δ x k)
  history : ∀ m ≥ n, Covers A Rel n t.history
    (reference M e δ (seriesTerm M e δ x) m c.instructions)

variable {c : Plan} {a y w : Row α} {t : Stage α}

lemma first_spec (ha : RelRow Rel a x) : Matches c A Rel M e δ x a 0 (first a) where
  size := rfl
  state := by
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,seriesTerm_zero]
    simpa [first,Array.getD_eq_getD_getElem?] using ha
  history _ _ := empty_covers _ _ _

lemma combine_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hy : RelRow Rel y (seriesTerm M e δ x (n-1)))
    (hw : RelRow Rel w (sampleField M e (seriesTerm M e δ x) n)) :
    RelRow Rel (combineRow A P.delta n y w) (seriesTerm M e δ x (n+1)) := by
  have h₁ : Rel (A.literal (n-1:ℕ)) ((n-1:ℕ):ℝ) := by simpa using H.literal (n-1:ℕ)
  have h₂ : Rel (A.literal ((n:ℚ)+1)⁻¹) ((n:ℝ)+1)⁻¹ := by
    simpa using H.literal ((n:ℚ)+1)⁻¹
  have h := H.scaleRow h₂ (H.addRow (H.scaleRow h₁ hy) (H.scaleRow hp.delta hw))
  rw [← seriesTerm_rec,inv_smul_smul₀ (by positivity)] at h
  exact h

/-- At each step we compare with every longer formal input. In particular
the same histories remain valid after adjoining the next state row. -/
theorem advance_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (ht : Matches c A Rel M e δ x a n t) :
    Matches c A Rel M e δ x a (n+1) (advance c A P a n t) := by
  let z := t.state.getD n a
  let h := sweep A P (output z) n t.history c.instructions
  have hz : Tracks Rel (output z) (seriesTerm M e δ x n) := (ht.state n le_rfl).output_spec
  have hh (m : ℕ) (hm : n ≤ m) : Covers A Rel (n+1) h
      (reference M e δ (seriesTerm M e δ x) m c.instructions) :=
    sweep_spec H hp hz hm c.instructions (ht.history m hm)
  have hc := c.output_spec H (hh n le_rfl) (sweep_size _ _ _ _ _ _)
  have hn := combine_spec H hp (ht.state (n-1) (Nat.sub_le n 1)) hc
  constructor
  · simp only [advance,Array.size_push,ht.size]
  · intro k hk
    rcases eq_or_ne k (n+1) with he|he
    · subst k
      rw [show (advance c A P a n t).state =
        t.state.push (combineRow A P.delta n (t.state.getD (n-1) a) (c.outputRow A h n)) from rfl,
        ← ht.size,getD_push_last,ht.size]
      exact hn
    simp only [advance,getD_push_lt _ _ (show k < t.state.size by rw [ht.size]; omega)]
    exact ht.state k (by omega)
  · exact fun m hm => hh m (by omega)

end Circuit

end Arithmetic

end ThreeBody.Space
