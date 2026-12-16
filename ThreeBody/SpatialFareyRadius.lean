module

public import ThreeBody.SpatialFareyBracket

/-! # A sharp measurement limit for recovering the required order -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


/-- The observation can be any real number with the stated absolute error.
Only the ratio has a denominator bound. -/
def Solves (G : ℝ) (D : ℕ) (ε : ℝ) (read : ℝ → ℕ) : Prop :=
  ∀ {q M y}, Input G q M → q.den≤D → |y-(q:ℝ)|≤ε → price M (read y)

def Possible (G : ℝ) (D : ℕ) (ε : ℝ) : Prop := ∃ read, Solves G D ε read

namespace Box
variable {B : Box}

def middle (B : Box) : ℚ := (B.left+B.right)/2

def predict (B : Box) (y : ℝ) : ℕ := if y<B.middle then 16 else 18

def radius (B : Box) : ℝ := 1/(2*(B.u:ℝ)*B.v)

lemma middle_eq (B : Box) : (B.middle:ℝ)=(B.left+B.right:ℝ)/2 := by
  simp [middle]

lemma Unit.radius (h : Unit B) : B.radius=((B.right:ℝ)-B.left)/2 := by
  rw [Box.radius,h.width]
  ring

theorem Ready.predicts (h : Ready D d B) (i : Diagram d a b c)
    (he : ε<B.radius) : Solves G D ε B.predict := by
  intro q M y hM hq hy
  rw [h.toUnit.radius] at he
  have hh := i.rational hM.shape.1 hM.shape.2
  rcases h.around hq with hu|hu
  · have hl : y<(B.middle:ℝ) := by
      rw [middle_eq]
      linarith only [(abs_le.mp hy).2,he,(Rat.cast_le (K:=ℝ)).mpr hu]
    rw [predict,ite_eq_left hl]
    exact hh.1.mpr ((h.smaller hq).mpr hu)
  have hr : (B.middle:ℝ)<y := by
    rw [middle_eq]
    linarith only [(abs_le.mp hy).1,he,(Rat.cast_le (K:=ℝ)).mpr hu]
  rw [predict,ite_eq_right hr.not_gt]
  exact hh.2.mpr ((h.larger hq).mpr hu)

/-- Equality is insufficient. The midpoint is a permissible noisy reading
for two real physical inputs which require different orders. -/
theorem Bracket.impossible (h : Bracket D d B) (i : Diagram d a b c)
    (hg : 0<G) (he : B.radius≤ε) : ¬ Possible G D ε := by
  rintro ⟨read,law⟩
  obtain ⟨⟨M,hM,h₁⟩,⟨N,hN,h₂⟩⟩ := h.inputs hg
  have ho := (Rat.cast_lt (K:=ℝ)).mpr h.toUnit.ordered
  rw [h.toUnit.radius] at he
  have hm := law (y:=B.middle) hM h₁ (by
    rw [middle_eq,abs_le]
    constructor <;> linarith only [he,ho])
  have hn := law (y:=B.middle) hN h₂ (by
    rw [middle_eq,abs_le]
    constructor <;> linarith only [he,ho])
  have ha := unique_order hm ((i.rational hM.shape.1 hM.shape.2).1.mpr h.lo)
  have hb := unique_order hn ((hN.exact i).mpr h.hi)
  omega

theorem Ready.sharp (h : Ready D d B) (i : Diagram d a b c) (hg : 0<G) :
    Possible G D ε ↔ ε<B.radius :=
  ⟨fun law => lt_of_not_ge (fun he => h.toBracket.impossible i hg he law),
    fun he => ⟨B.predict,h.predicts i he⟩⟩

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
