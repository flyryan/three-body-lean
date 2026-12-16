module

public import ThreeBody.SpatialRoundingLong

/-! # Relative error and the common reading at the sharp threshold -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

def Relative (G : ℝ) (D : ℕ) (ε : ℝ) :=
  ∃ F : ℝ → ℕ, ∀ {q M y}, Input G q M → q.den≤D →
    |y-(q:ℝ)|≤ε*q → price M (F y)

def tolerance (B : Box) : ℝ := 1/factor B

def pivot (B : Box) : ℝ := (1+tolerance B)*B.left

lemma interior (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    0<tolerance B ∧ tolerance B<1 := by
  have hd := ht.u.trans_le ht.u_bound
  have hx := (scale_size h ht).1
  have hn : (1:ℝ)<factor B := by exact_mod_cast (show 1<factor B by omega)
  exact ⟨div_pos one_pos (zero_lt_one.trans hn),(div_lt_one (zero_lt_one.trans hn)).mpr hn⟩

lemma from_right (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    pivot B=(1-tolerance B)*B.right := by
  have hh : (B.left:ℝ)+B.right=(factor B:ℝ)*(B.right-B.left:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (factor_eq ht.toUnit)
  have hx := (scale_size h ht).1
  have hn : (0:ℝ)<factor B := by exact_mod_cast (show 0<factor B by omega)
  unfold pivot tolerance
  field_simp
  linarith only [hh]

lemma conflict (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (hg : 0<G)
    (he : tolerance B≤ε) : ¬Relative G D ε := by
  rintro ⟨F,hF⟩
  obtain ⟨⟨M,hM,h₁⟩,⟨N,hN,h₂⟩⟩ := ht.toBracket.inputs hg
  have hl := (Rat.cast_pos (K:=ℝ)).mpr (pos ht)
  have hr := (Rat.cast_pos (K:=ℝ)).mpr ((pos ht).trans ht.toUnit.ordered)
  have hx := (interior h ht).1
  have hv := hF (y:=pivot B) hM h₁ (by
    rw [pivot,abs_le]
    constructor <;> linarith only [mul_pos hx hl,mul_le_mul_of_nonneg_right he hl.le])
  have hu := hF (y:=pivot B) hN h₂ (by
    rw [from_right h ht,abs_le]
    constructor <;> linarith only [mul_pos hx hr,mul_le_mul_of_nonneg_right he hr.le])
  have a := unique_order hv ((h.rational hM.shape.1 hM.shape.2).1.mpr ht.lo)
  have b := unique_order hu ((hN.exact h).mpr ht.hi)
  omega

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
