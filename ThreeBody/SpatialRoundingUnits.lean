module

public import ThreeBody.SpatialRoundingWorst

/-! # A rounded instrument may report the heavy ratio in any positive rational unit -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

/-- Divide q by u, then round directly to n binary places. -/
def InUnits (G : ℝ) (D : ℕ) (u : ℚ) (n : ℕ) :=
  ∃ F : ℕ → ℕ, ∀ {q M}, Input G q M → q.den≤D → price M (F (nearest (2^n) (q/u)))

lemma ordinary : InUnits G D 1 n ↔ Success G D (2^n) := by
  simp only [InUnits,div_one,Success]

lemma codes (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (hg : 0<G) (hu : 0<u) :
    InUnits G D u n ↔ nearest (2^n) (B.left/u)<nearest (2^n) (B.right/u) := by
  have mono : Monotone (fun r : ℚ => nearest (2^n) (r/u)) :=
    fun _ _ hz => ordered _ (div_le_div_of_nonneg_right hz hu.le)
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨⟨M,hM,h₁⟩,⟨N,hN,h₂⟩⟩ := ht.toBracket.inputs hg
    have a := unique_order (hF hM h₁) ((h.rational hM.shape.1 hM.shape.2).1.mpr ht.lo)
    have b := unique_order (hF hN h₂) ((hN.exact h).mpr ht.hi)
    apply (mono ht.toUnit.ordered.le).lt_of_ne
    intro he
    dsimp only at he
    rw [he] at a
    omega
  intro he
  refine ⟨fun z => if z≤nearest (2^n) (B.left/u) then 16 else 18,?_⟩
  intro q M hM hq
  dsimp only
  rcases ht.around hq with hl|hr
  · have hx := mono hl
    dsimp only at hx
    rw [ite_eq_left hx]
    exact (h.rational hM.shape.1 hM.shape.2).1.mpr ((ht.smaller hq).mpr hl)
  have hx := he.trans_le (mono hr)
  dsimp only at hx
  rw [ite_eq_right hx.not_ge]
  exact (hM.exact h).mpr ((ht.larger hq).mpr hr)

/-- The sum of the two opposing ratios divided by their difference. -/
def factor (B : Box) := B.u*B.r+B.l*B.v

lemma factor_eq (ht : Box.Unit B) :
    B.left+B.right=(factor B:ℚ)*(B.right-B.left) := by
  have h₁ := ht.u
  have h₂ := ht.v
  have hw : B.right-B.left=1/((B.u:ℚ)*B.v) := by
    apply (Rat.cast_injective (α:=ℝ))
    push_cast
    exact ht.width
  rw [hw,factor,Box.left,Box.right]
  push_cast
  field_simp
  ring

lemma scale_test (ht : Box.Unit B) :
    B.left+B.right≤(2:ℚ)^n*(B.right-B.left) ↔ factor B≤2^n := by
  rw [factor_eq ht,mul_le_mul_iff_left₀ (sub_pos.mpr ht.ordered)]
  norm_cast

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
