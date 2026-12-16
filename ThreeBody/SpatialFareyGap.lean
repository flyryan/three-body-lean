module

public import ThreeBody.SpaceRarityPhysicalTests

/-! # An exact gap in all fractions of bounded denominator -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


structure Box where
  l : ℕ
  u : ℕ
  r : ℕ
  v : ℕ
  deriving Repr, DecidableEq

namespace Box

def left (B : Box) : ℚ := (B.l:ℚ)/B.u
def right (B : Box) : ℚ := (B.r:ℚ)/B.v

structure Unit (B : Box) : Prop where
  u : 0<B.u
  v : 0<B.v
  det : B.u*B.r=B.l*B.v+1

variable {B : Box}

lemma denominator (n : ℕ) (h : 0<m) : ((n:ℚ)/m).den ≤ m := by
  have hd := Rat.den_dvd (n:ℤ) (m:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast,Int.ofNat_dvd] at hd
  exact Nat.le_of_dvd h hd

lemma Unit.width (H : Unit B) :
    (B.right:ℝ)-B.left=1/((B.u:ℝ)*B.v) := by
  have hu := H.u
  have hv := H.v
  have hh : (B.u:ℝ)*B.r=(B.l:ℝ)*B.v+1 := by exact_mod_cast H.det
  simp only [right,left,Rat.cast_div,Rat.cast_natCast]
  field_simp
  linarith only [hh]

lemma Unit.ordered (H : Unit B) : B.left<B.right := by
  have hu := H.u
  have hv := H.v
  apply (Rat.cast_lt (K:=ℝ)).mp
  exact sub_pos.mp (H.width ▸ (by positivity : (0:ℝ)<1/(B.u*B.v:ℝ)))

/-- A rational strictly between neighboring fractions has denominator
at least the sum of their denominators. -/
lemma Unit.gap (H : Unit B) (hl : B.left<q) (hr : q<B.right) : B.u+B.v≤q.den := by
  have hu := H.u
  have hv := H.v
  have hq := q.den_pos
  rw [left,←q.num_div_den] at hl
  rw [right,←q.num_div_den] at hr
  have h₁ : (B.l:ℤ)*q.den<q.num*B.u := by
    exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp hl
  have h₂ : q.num*(B.v:ℤ)<(B.r:ℤ)*q.den := by
    exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp hr
  have he : (B.u:ℤ)*B.r=(B.l:ℤ)*B.v+1 := by exact_mod_cast H.det
  have hn : (B.u:ℤ)+B.v≤(q.den:ℤ) := by
    linarith only [congrArg (fun r : ℤ => r*q.den) he,
      mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h₁) (Int.natCast_nonneg B.v),
      mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h₂) (Int.natCast_nonneg B.u)]
  exact_mod_cast hn

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
