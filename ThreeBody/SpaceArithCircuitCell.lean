module

public import ThreeBody.SpaceArithCircuitRun
public import ThreeBody.SpaceArithFormal

/-! # A coefficient history per instruction, with precise coverage invariants -/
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

abbrev History (α : Type) := Array (Array α)

def cell (A : Ops α) (h : History α) (i k : ℕ) := read A (h.getD i #[]) k

/-- The stored prefix of a single scalar result. -/
structure FitsCell (A : Ops α) (Rel : α → ℝ → Prop) (n : ℕ) (t : Array α) (p : ℝ[X]) : Prop where
  size : t.size = n
  good : ∀ k < n, Rel (read A t k) (p.coeff k)

/-- Only instructions in the reference prefix are required. This allows
the old full table to be used while constructing a shorter new prefix. -/
def Covers (A : Ops α) (Rel : α → ℝ → Prop) (n : ℕ)
    (h : History α) (w : Array ℝ[X]) : Prop :=
  ∀ i < w.size, FitsCell A Rel n (h.getD i #[]) (read formalOps w i)

lemma getD_push_lt {β : Type} {t : Array β} (x d : β) (hi : i < t.size) :
    (t.push x).getD i d = t.getD i d := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,ite_eq_right hi.ne]

lemma getD_push_last {β : Type} (t : Array β) (x d : β) :
    (t.push x).getD t.size d = x := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,ite_true,Option.getD_some]

variable {t : Array α} {p : ℝ[X]} {h : History α} {w : Array ℝ[X]}

lemma FitsCell.push {a : α} (ht : FitsCell A Rel n t p) (ha : Rel a (p.coeff n)) :
    FitsCell A Rel (n+1) (t.push a) p where
  size := by rw [Array.size_push,ht.size]
  good := by
    intro j hj
    rcases eq_or_ne j n with rfl|hne
    · rw [read,← ht.size,getD_push_last,ht.size]
      exact ha
    rw [read,getD_push_lt _ _ (show j < t.size by rw [ht.size]; omega)]
    exact ht.good j (by omega)

lemma empty_covers (A : Ops α) (Rel : α → ℝ → Prop) (w : Array ℝ[X]) :
    Covers A Rel 0 #[] w := by
  intro i _
  refine ⟨?_,fun k hk => by omega⟩
  simp [Array.getD_eq_getD_getElem?]

lemma Covers.prefix (hc : Covers A Rel n h (w.push p)) : Covers A Rel n h w := by
  intro i hi
  have he := hc i (by rw [Array.size_push]; omega)
  rw [read,getD_push_lt _ _ hi] at he
  exact he

lemma Covers.last (hc : Covers A Rel n h (w.push p)) :
    FitsCell A Rel n (h.getD w.size #[]) p := by
  have he := hc w.size (by simp)
  rw [read,getD_push_last] at he
  exact he

lemma Covers.push (hc : Covers A Rel n h w) (hs : h.size = w.size)
    (ht : FitsCell A Rel n t p) : Covers A Rel n (h.push t) (w.push p) := by
  intro i hi
  rw [Array.size_push] at hi
  rcases eq_or_ne i w.size with rfl|hne
  · rw [read,getD_push_last,← hs,getD_push_last]
    exact ht
  have hi' : i < w.size := by omega
  rw [getD_push_lt _ _ (show i < h.size by omega),read,getD_push_lt _ _ hi']
  exact hc _ hi'

lemma Covers.valid (H : Models A Rel) (hc : Covers A Rel n h w) (hs : h.size = w.size)
    (i k : ℕ) (hk : k < n) : Rel (cell A h i k) ((read formalOps w i).coeff k) := by
  by_cases hi : i < w.size
  · exact (hc i hi).good _ hk
  have hi' : ¬i < h.size := by omega
  simpa [cell,read,Array.getD_eq_getD_getElem?,hi,hi',formalOps] using H.zero

end Circuit

end Arithmetic

end ThreeBody.Space
