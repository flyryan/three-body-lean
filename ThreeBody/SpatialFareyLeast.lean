module

public import ThreeBody.SpatialFareyInvert

/-! # An executable continued-fraction search with no user-supplied fuel -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Segment
variable {A B C E i j x y : ℕ}

def simplest (A B C E : ℕ) : ℕ × ℕ :=
  if A=A/B*B then (A/B,1)
  else if A-A/B*B<B ∧ C-A/B*E<E then
    unfoldStep (A/B) (simplest E (C-A/B*E) B (A-A/B*B))
  else (A/B+1,1)
termination_by B+E
decreasing_by omega

theorem minimum {A B C E : ℕ} (h : Bounds A B C E) : Best A B C E (simplest A B C E) := by
  rw [simplest]
  have hu : A < A/B*B+B := Nat.lt_div_mul_add h.first
  have hl : A/B*B≤A := by simpa only [Nat.mul_comm] using Nat.mul_div_le A B
  split
  · rename_i hh
    exact h.whole hh
  rename_i ht
  have hm := hl.lt_of_ne (Ne.symm ht)
  split
  · exact back h hm (minimum (h.step hm))
  rename_i hn
  refine next_integer hm ?_ ?_ <;> rw [Nat.add_mul,one_mul] <;> have := h.last <;> omega
termination_by B+E
decreasing_by omega

theorem iff_cap (h : Bounds A B C E) :
    (simplest A B C E).2≤D ↔ ∃ x y, In A B C E x y ∧ y≤D := by
  have he := minimum h
  exact ⟨fun hd => ⟨_,_,he.contains,hd⟩,by
    rintro ⟨_,_,hk,hd⟩
    exact (he.least hk).2.trans hd⟩

end Segment

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
