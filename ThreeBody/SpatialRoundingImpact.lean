module

public import ThreeBody.SpatialRoundingResolution

/-! # The exact grid test for a specified mass family at collision -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

open Rarity.Cut.Farey.Box
variable {B : Box} {δ α β γ : ℝ}

/-- A successful decision based solely on the integer sent by the sensor. -/
def Success (G : ℝ) (D j : ℕ) :=
  ∃ F : ℕ → ℕ, ∀ {q M}, Input G q M → q.den≤D → price M (F (nearest j q))

def separated (B : Box) (j : ℕ) :=
  nearest j B.left<nearest j B.right

def decode (B : Box) (j z : ℕ) := if z≤nearest j B.left then 16 else 18

theorem decoded (h : Diagram δ α β γ) (ht : Box.Ready D δ B)
    (hj : separated B j) (hM : Input G q M) (hq : q.den≤D) :
    price M (decode B j (nearest j q)) := by
  have hs := h.rational hM.shape.1 hM.shape.2
  rcases ht.around hq with hu|hu
  · rw [decode,ite_eq_left (ordered j hu)]
    exact hs.1.mpr ((ht.smaller hq).mpr hu)
  have hp : nearest j B.left<nearest j q := lt_of_lt_of_le hj (ordered j hu)
  rw [decode,ite_eq_right hp.not_ge]
  exact hs.2.mpr ((ht.larger hq).mpr hu)

theorem test_grid (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (hg : 0<G) :
    Success G D j ↔ separated B j := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨⟨M,hM,hu⟩,⟨N,hN,hv⟩⟩ := ht.toBracket.inputs hg
    have h₁ := unique_order (hF hM hu) ((h.rational hM.shape.1 hM.shape.2).1.mpr ht.lo)
    have h₂ := unique_order (hF hN hv) ((hN.exact h).mpr ht.hi)
    apply (ordered j ht.toUnit.ordered.le).lt_of_ne
    intro he
    rw [he] at h₁
    omega
  exact fun hj => ⟨decode B j,fun hm hq => decoded h ht hj hm hq⟩

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
