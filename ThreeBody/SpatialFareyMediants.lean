module

public import ThreeBody.SpatialFareySeek

/-! # Jumping by an integer multiple of one endpoint -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}

def lower (B : Box) (k : ℕ) : Box :=
  ⟨B.l+k*B.r,B.u+k*B.v,B.r,B.v⟩

def upper (B : Box) (k : ℕ) : Box :=
  ⟨B.l,B.u,B.r+k*B.l,B.v+k*B.u⟩

def center (B : Box) := ((B.l+B.r:ℕ):ℚ)/(B.u+B.v:ℕ)

lemma Unit.lower (h : Unit B) (k : ℕ) : (B.lower k).Unit := by
  refine ⟨lt_of_lt_of_le h.u (Nat.le_add_right _ _),h.v,?_⟩
  simp only [Box.lower,add_mul,h.det]
  ring

lemma Unit.upper (h : Unit B) (k : ℕ) : (B.upper k).Unit := by
  refine ⟨h.u,lt_of_lt_of_le h.v (Nat.le_add_right _ _),?_⟩
  simp only [Box.upper,mul_add,h.det]
  ring

lemma Unit.grows (h : Unit B) (k : ℕ) : B.left≤(B.lower k).left := by
  have hu := h.u
  have hv := h.v
  have hd : (B.l:ℚ)*B.v≤(B.u:ℚ)*B.r := by
    exact_mod_cast (show B.l*B.v ≤ B.u*B.r by rw [h.det]; omega)
  simp only [left,Box.lower,Nat.cast_add,Nat.cast_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) k)]

@[simp] lemma lower_zero (B : Box) : B.lower 0=B := by simp [lower]
@[simp] lemma upper_zero (B : Box) : B.upper 0=B := by simp [upper]

lemma lower_center (B : Box) (k : ℕ) : (B.lower (k+1)).left=(B.lower k).center := by
  simp only [center,left,lower,Nat.succ_mul,add_assoc]

lemma upper_center (B : Box) (k : ℕ) : (B.upper (k+1)).right=(B.upper k).center := by
  simp only [center,right,upper,Nat.succ_mul]
  congr 2 <;> omega

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
