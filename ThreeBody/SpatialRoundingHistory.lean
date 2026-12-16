module

public import ThreeBody.SpatialRoundingGuarantee

/-! # The first working place is optimal with access to all earlier rounded readings -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

def upTo (q : ℚ) (n : ℕ) : Fin (n+1) → ℕ :=
  fun k => nearest (2^k.val) q

def History (G : ℝ) (D n : ℕ) :=
  ∃ F : (Fin (n+1) → ℕ) → ℕ, ∀ {q M}, Input G q M → q.den≤D → price M (F (upTo q n))

theorem history (hd : 0<D) (hg : 0<G) :
    History G D n ↔ (places D).1≤n := by
  let B := (solve D).1
  obtain ⟨δ,α,β,γ,h⟩ := diagram
  have ht : Box.Ready D δ B := ready hd h
  constructor
  · rintro ⟨F,hF⟩
    by_contra! hn
    have he : upTo B.left n=upTo B.right n := by
      funext k
      apply le_antisymm (ordered _ ht.toUnit.ordered.le)
      apply le_of_not_gt
      intro hh
      have hx : (places D).1≤k.val := least (B:=B) hh (Nat.zero_le _)
      omega
    obtain ⟨⟨M,hM,h₁⟩,⟨N,hN,h₂⟩⟩ := ht.toBracket.inputs hg
    have hx := unique_order (hF hM h₁) ((h.rational hM.shape.1 hM.shape.2).1.mpr ht.lo)
    have hy := unique_order (hF hN h₂) ((hN.exact h).mpr ht.hi)
    rw [he] at hx
    omega
  intro hn
  obtain ⟨f,hf⟩ := (valid hd hg (n:=(places D).1)).mpr (.inl rfl)
  exact ⟨fun X => f (X ⟨_,Nat.lt_succ_of_le hn⟩),fun hM hq => hf hM hq⟩

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
