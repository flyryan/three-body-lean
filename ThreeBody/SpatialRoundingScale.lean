module

public import ThreeBody.SpatialRoundingUnits

/-! # The sharp gap over choices of reporting unit -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

lemma pos (ht : Box.Ready D δ B) : 0<B.left := lt_of_lt_of_le (by norm_num) ht.floor
lemma sum_pos (ht : Box.Ready D δ B) : 0<B.left+B.right :=
  add_pos (pos ht) ((pos ht).trans ht.toUnit.ordered)

theorem upper (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (hg : 0<G)
    (hu : 0<u) (hi : InUnits G D u i) (hn : 0<n) (hf : factor B≤2^n) :
    InUnits G D u (i+n) := by
  rw [codes h ht hg hu] at hi ⊢
  apply far (div_pos (pos ht) hu) (div_lt_div_of_pos_right ht.toUnit.ordered hu) hi hn
  rw [←add_div,←sub_div,←mul_div_assoc,div_le_div_iff_of_pos_right hu]
  exact (scale_test ht.toUnit).mpr hf

theorem centered (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (hg : 0<G) :
    InUnits G D (B.left+B.right) n ↔ n=0 ∨ factor B≤2^n := by
  rw [codes h ht hg (sum_pos ht),unit_choice (pos ht) ht.toUnit.ordered,
    scale_test ht.toUnit]

/-- Exactly when success at one precision guarantees success after n
further binary places, regardless of the unit chosen before the reading. -/
theorem worst (hd : 0<D) (hg : 0<G) (hn : 0<n) :
    (∀ u : ℚ, 0<u → ∀ i, InUnits G D u i → InUnits G D u (i+n)) ↔
      factor (solve D).1≤2^n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have ht := ready hd h
  constructor
  · intro ha
    have hz := ha _ (sum_pos ht) 0 ((centered h ht hg).mpr (.inl rfl))
    rw [zero_add] at hz
    exact ((centered h ht hg).mp hz).resolve_left hn.ne'
  exact fun hf _ hu _ hi => upper h ht hg hu hi hn hf

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
