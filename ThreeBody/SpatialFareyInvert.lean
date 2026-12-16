module

public import ThreeBody.SpatialFareySegment

/-! # The continued-fraction step preserves numerator and denominator bounds -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Segment
variable {A B C E i j x y : ℕ}

lemma reduce (h : In A B C E x y) (hl : i*B<A) :
    In E (C-i*E) B (A-i*B) y (x-i*y) := by
  refine ⟨Nat.sub_pos_of_lt (strict h hl),?_,?_⟩
  · rw [Nat.mul_sub,Nat.mul_sub,show E*(i*y)=y*(i*E) by ring]
    exact Nat.sub_le_sub_right (by simpa [mul_comm] using h.right) _
  rw [Nat.mul_sub,Nat.mul_sub,show y*(i*B)=B*(i*y) by ring]
  exact Nat.sub_le_sub_right (by simpa [mul_comm] using h.left) _

lemma restore (z : Bounds A B C E) (hl : i*B<A)
    (h : In E (C-i*E) B (A-i*B) x y) : In A B C E (i*x+y) x := by
  have hx : 0<x := by
    by_contra! he
    have h₀ : x=0 := Nat.eq_zero_of_le_zero he
    have ha := h.left
    rw [h₀,zero_mul] at ha
    exact (Nat.mul_pos z.last h.pos).not_ge ha
  refine ⟨hx,?_,?_⟩
  · have hv := Nat.sub_add_cancel hl.le
    linarith only [congrArg (fun u => x*u) hv,h.right]
  have ht : i*E<C := strict ⟨z.last,z.order,le_rfl⟩ hl
  have hv := Nat.sub_add_cancel ht.le
  linarith only [congrArg (fun u => x*u) hv,h.left]

def unfoldStep (i : ℕ) (p : ℕ × ℕ) := (i*p.1+p.2,p.1)

lemma back {p : ℕ × ℕ} (z : Bounds A B C E) (hl : i*B<A)
    (h : Best E (C-i*E) B (A-i*B) p) : Best A B C E (unfoldStep i p) := by
  refine ⟨restore z hl h.contains,fun {x y} hx => ?_⟩
  obtain ⟨ha,hb⟩ := h.least (reduce hx hl)
  exact ⟨(Nat.add_le_add (Nat.mul_le_mul_left i ha) hb).trans
    (Nat.add_sub_of_le (strict hx hl).le).le,ha⟩

end Segment

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
