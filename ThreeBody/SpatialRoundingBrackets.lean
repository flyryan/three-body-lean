module

public import ThreeBody.SpatialRoundingImpact

/-! # A finite bound on the search for rounded measurements -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

lemma coarse (ht : Box.Ready D δ B) (hn : B.bits≤n+1) :
    separated B (2^n) := by
  apply apart (le_trans (by norm_num) ht.floor)
  have hh := ht.toUnit.bits_iff.mpr hn
  rw [ht.toUnit.radius,pow_succ] at hh
  have hb : 0<(2:ℝ)^n := by positivity
  have he : 1<(2:ℝ)^n*(B.right-B.left:ℝ) := by
    linarith only [(div_lt_iff₀ (by positivity)).mp hh]
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa only [Rat.cast_one,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,
    Nat.cast_ofNat] using he.le

lemma tail (ht : Box.Ready D δ B) (hi : separated B (2^i))
    (hj : separated B (2^j)) (hij : i<j) (hn : j≤n) :
    separated B (2^n) := by
  rcases hn.eq_or_lt with h|h
  · rwa [←h]
  obtain ⟨m,he⟩ := refine_scale hij
  apply later (le_trans (by norm_num) ht.floor) ht.toUnit.ordered.le hi hj he
  simpa only [pow_succ'] using (Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤n from h))

/-- Measure actual separation of the two endpoint codes. -/
def passes (B : Box) (n : ℕ) : Bool :=
  decide (nearest (2^n) B.left<nearest (2^n) B.right)

lemma passes_iff : passes B n=true ↔ separated B (2^n) := by
  rw [passes,decide_eq_true_eq]
  rfl

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
