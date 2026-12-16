module

public import ThreeBody.SpatialRoundingSeek

/-! # The exact set of usable binary precisions from two integers -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

/-- First and second good places, each searched for only up to the
absolute-error guarantee. -/
def profile (B : Box) : ℕ × ℕ :=
  let i := scan B 0 (B.bits-1)
  (i,scan B (i+1) (B.bits-(i+1)))

lemma limits (B : Box) :
    (profile B).1<(profile B).2 ∧ (profile B).2≤B.bits := by
  let i := scan B 0 (B.bits-1)
  have hi : i≤0+(B.bits-1) := (range B _ _).2
  have h : 0<B.bits := Nat.succ_pos _
  have hj := range B (i+1) (B.bits-(i+1))
  change i<_ ∧ _≤B.bits
  exact ⟨hj.1,hj.2.trans (by omega)⟩

lemma both (ht : Box.Ready D δ B) :
    separated B (2^(profile B).1) ∧ separated B (2^(profile B).2) := by
  unfold profile
  dsimp only
  constructor <;> apply succeeds <;> apply coarse ht <;> omega

theorem profile_spec (ht : Box.Ready D δ B) :
    separated B (2^n) ↔ n=(profile B).1 ∨ (profile B).2≤n := by
  obtain ⟨hi,hj⟩ := both ht
  constructor
  · intro hn
    have hs : (profile B).1≤n := least hn (Nat.zero_le n)
    rcases hs.eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (least hn (show (profile B).1+1≤n from h))
  rintro (rfl|hn)
  · exact hi
  exact tail ht hi hj (limits B).1 hn

theorem exact_set (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (hg : 0<G) :
    Success G D (2^n) ↔ n=(profile B).1 ∨ (profile B).2≤n :=
  (test_grid h ht hg).trans (profile_spec ht)

def places (D : ℕ) := profile (solve D).1

theorem valid (hd : 0<D) (hg : 0<G) :
    Success G D (2^n) ↔ n=(places D).1 ∨ (places D).2≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  exact exact_set h (ready hd h) hg

theorem use_grid (hd : 0<D) (hg : 0<G)
    (hn : n=(places D).1 ∨ (places D).2≤n) (hM : Input G q M) (hq : q.den≤D) :
    price M (decode (solve D).1 (2^n) (nearest (2^n) q)) := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have hm := (test_grid h (ready hd h) hg).mp ((valid hd hg).mpr hn)
  exact decoded h (ready hd h) hm hM hq

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
