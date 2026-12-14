module

public import ThreeBody.SpaceNewtonDecodeOutliers

/-! # A common level is crossed in two disjoint multiplier intervals for each single reading -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

/-- In numerator units. -/
def level (i : Index) : ℚ := (pickOutput i).head + (quad i:ℚ)/4

def edgeBelow (i : Index) (y : ℚ) : Prop :=
  arithmetic y (coefficients i) + (pickOutput i).radius < level i

def edgeAbove (i : Index) (y : ℚ) : Prop :=
  level i < arithmetic y (coefficients i) - (pickOutput i).radius

instance (i : Index) (y : ℚ) : Decidable (edgeBelow i y) := by unfold edgeBelow; infer_instance
instance (i : Index) (y : ℚ) : Decidable (edgeAbove i y) := by unfold edgeAbove; infer_instance

def turns (i : Index) : Prop :=
  (edgeAbove i (-1) ∧ edgeBelow i (-1/4) ∧ edgeBelow i (1/4) ∧ edgeAbove i 1) ∨
  (edgeBelow i (-1) ∧ edgeAbove i (-1/4) ∧ edgeAbove i (1/4) ∧ edgeBelow i 1)

instance (i : Index) : Decidable (turns i) := by unfold turns; infer_instance

set_option maxHeartbeats 3000000 in
theorem all_turn : ∀ i, turns i := by decide +kernel

variable {v₀ : ℝ → ℝ} {i : Index} {r : ℚ}
noncomputable def threshold (i : Index) : ℝ := level i / (Seven.base:ℝ)

lemma at_test (hh : (pickOutput i).encloses r (v₀ r)) :
    |v₀ r * Seven.base - (arithmetic r (coefficients i):ℝ)| ≤ ((pickOutput i).radius:ℝ) := by
  rw [arithmetic_cast,coefficients,ev,link]
  exact Seven.Output.error_bound hh

lemma test_above (hh : (pickOutput i).encloses r (v₀ r)) (hu : edgeAbove i r) :
    threshold i < v₀ r := by
  rw [threshold,div_lt_iff₀ Seven.base_pos]
  have hw := (Rat.cast_lt (K:=ℝ)).mpr hu
  rw [Rat.cast_sub,Rat.cast_natCast] at hw
  linarith only [hw,(abs_le.mp (at_test hh)).1]

lemma test_below (hh : (pickOutput i).encloses r (v₀ r)) (hu : edgeBelow i r) :
    v₀ r < threshold i := by
  rw [threshold,lt_div_iff₀ Seven.base_pos]
  have hw := (Rat.cast_lt (K:=ℝ)).mpr hu
  rw [Rat.cast_add,Rat.cast_natCast] at hw
  linarith only [hw,(abs_le.mp (at_test hh)).2]

/-- Any continuous response within the stated enclosures actually
duplicates one reading at two physical multipliers more than one apart. -/
theorem ambiguous (i : Index) (hc : ContinuousOn v₀ (Icc (-1:ℝ) 1))
    (hh : ∀ x ∈ Icc (-1:ℝ) 1, (pickOutput i).encloses x (v₀ x)) :
    ∃ x ∈ Ioo (-1:ℝ) (-1/4), ∃ y ∈ Ioo (1/4:ℝ) 1, v₀ x = v₀ y ∧ 1 < 2*y-2*x := by
  have h₁ := hh ((-1:ℚ):ℝ) (by norm_num)
  have h₂ := hh ((-1/4:ℚ):ℝ) (by norm_num)
  have h₃ := hh ((1/4:ℚ):ℝ) (by norm_num)
  have h₄ := hh ((1:ℚ):ℝ) (by norm_num)
  have hl := hc.mono (show Icc (-1:ℝ) (-1/4) ⊆ Icc (-1) 1 from
    Icc_subset_Icc le_rfl (by norm_num))
  have hr := hc.mono (show Icc (1/4:ℝ) 1 ⊆ Icc (-1) 1 from
    Icc_subset_Icc (by norm_num) le_rfl)
  have ht : threshold i ∈ v₀ '' Ioo (-1:ℝ) (-1/4) ∧ threshold i ∈ v₀ '' Ioo (1/4:ℝ) 1 := by
    rcases all_turn i with ⟨ha,hb,hc',hd⟩|⟨ha,hb,hc',hd⟩
    · exact ⟨intermediate_value_Ioo' (by norm_num) hl
        ⟨by simpa using test_below h₂ hb,by simpa using test_above h₁ ha⟩,
        intermediate_value_Ioo (by norm_num) hr
        ⟨by simpa using test_below h₃ hc',by simpa using test_above h₄ hd⟩⟩
    exact ⟨intermediate_value_Ioo (by norm_num) hl
        ⟨by simpa using test_below h₁ ha,by simpa using test_above h₂ hb⟩,
        intermediate_value_Ioo' (by norm_num) hr
        ⟨by simpa using test_below h₄ hd,by simpa using test_above h₃ hc'⟩⟩
  obtain ⟨⟨a,ha,hu⟩,⟨b,hb,hv⟩⟩ := ht
  exact ⟨a,ha,b,hb,hu.trans hv.symm,by linarith only [ha.2,hb.1]⟩

end Ribbon.Recover

end Newton

end ThreeBody.Space
