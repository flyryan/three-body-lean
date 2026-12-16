module

public import ThreeBody.SpatialRoundingCell

/-! # One or two extra places for noise after the second reliable rounding -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

lemma first_low (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    (profile B).1+2≤B.bits := by
  have hu := ht.u
  have hv := ht.v
  rw [Box.bits,Nat.succ_le_succ_iff,Nat.le_log2 (by positivity),pow_succ',mul_assoc]
  exact Nat.mul_le_mul_left _ (first_limit h ht)

lemma second_low (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    (profile B).2<B.bits := by
  have h₀ := first_low h ht
  have ht' := coarse (n:=B.bits-1) ht (by omega)
  rcases (profile_spec ht).mp ht' with hl|hr <;> omega

lemma second_high (ht : Box.Ready D δ B) : B.bits≤(profile B).2+2 := by
  obtain ⟨hp,hq⟩ := both ht
  obtain ⟨m,he⟩ := refine_scale (limits B).1
  have hr : 0≤B.right := le_trans (by norm_num) (ht.floor.trans ht.toUnit.ordered.le)
  have hx := (Rat.cast_lt (K:=ℝ)).mpr (twice hr hp hq he)
  push_cast at hx
  rw [ht.toUnit.width,←div_eq_mul_one_div] at hx
  have hu := ht.u
  have hv := ht.v
  rw [lt_div_iff₀ (by positivity),one_mul] at hx
  have hm : B.u*B.v < 2*2^(profile B).2 := by exact_mod_cast hx
  rw [Box.bits,Nat.succ_le_succ_iff,←Nat.lt_succ_iff,Nat.log2_lt (by positivity),
    pow_succ',pow_succ',mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hm (by decide)

/-- If j is the second successful nearest rounding, arbitrary bounded
absolute error needs exactly j+1 or j+2 places. -/
theorem bridge (hd : 0<D) :
    (solve D).1.bits=(places D).2+1 ∨ (solve D).1.bits=(places D).2+2 := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have ht := ready hd h
  have hu := second_low h ht
  have hv := second_high ht
  unfold places
  omega

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
