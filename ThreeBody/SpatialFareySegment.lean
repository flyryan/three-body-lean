module

public import ThreeBody.SpatialFareyRefine

/-! # A minimum-denominator fraction in a closed interval -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Segment
variable {A B C E i j x y : ℕ}

structure Bounds (A B C E : ℕ) : Prop where
  first : 0<B
  last : 0<E
  order : A*E≤C*B

structure In (A B C E x y : ℕ) : Prop where
  pos : 0<y
  left : A*y≤x*B
  right : x*E≤C*y

structure Best (A B C E : ℕ) (z : ℕ × ℕ) : Prop where
  contains : In A B C E z.1 z.2
  least : ∀ {x y}, In A B C E x y → z.1≤x ∧ z.2≤y

lemma floor (h : In A B C E x y) (hb : 0<B) (hl : i*B≤A) : i*y ≤ x := by
  apply Nat.le_of_mul_le_mul_right _ hb
  exact le_trans (le_of_eq (by ring : i*y*B=i*B*y)) ((Nat.mul_le_mul_right y hl).trans h.left)

lemma strict (h : In A B C E x y) (hl : i*B<A) : i*y < x := by
  by_contra! hn
  have hx := Nat.mul_lt_mul_of_pos_right hl h.pos
  linarith only [h.left,hx,Nat.mul_le_mul_right B hn]

lemma Bounds.whole (h : Bounds A B C E) (hl : A=i*B) : Best A B C E (i,1) := by
  subst A
  refine ⟨⟨Nat.one_pos,by simp,?_⟩,fun {x y} hx => ?_⟩
  · simp only [mul_one]
    apply Nat.le_of_mul_le_mul_right _ h.first
    linarith only [h.order]
  exact ⟨(Nat.le_mul_of_pos_right _ hx.pos).trans (floor hx h.first le_rfl),hx.pos⟩

lemma next_integer (hl : i*B<A)
    (hu : A≤(i+1)*B) (hh : (i+1)*E≤C) : Best A B C E (i+1,1) := by
  refine ⟨⟨Nat.one_pos,by simpa using hu,by simpa using hh⟩,fun {x y} hx => ?_⟩
  exact ⟨Nat.succ_le_of_lt ((Nat.le_mul_of_pos_right i hx.pos).trans_lt
    (strict hx hl)),hx.pos⟩

lemma Bounds.step (h : Bounds A B C E) (hl : i*B<A) :
    Bounds E (C-i*E) B (A-i*B) := by
  have ht : i*E<C := strict ⟨h.last,h.order,le_rfl⟩ hl
  refine ⟨Nat.sub_pos_of_lt ht,Nat.sub_pos_of_lt hl,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  rw [show E*(i*B)=B*(i*E) by ring]
  exact Nat.sub_le_sub_right (by simpa [mul_comm] using h.order) _

end Segment

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
