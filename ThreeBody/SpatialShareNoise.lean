module

public import ThreeBody.SpatialShareBinary

/-! # The sharp limit when a measurement has an arbitrary absolute error -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Reading
open Cut.Farey
variable {s p : ℚ} {b c x y ε : ℝ} {j n m : ℕ}

def Allows (ε : ℝ) :=
  ∃ F : ℝ → ℕ, ∀ {s b c y}, Pair s b c → |y-(s:ℝ)|≤ε → Tally b c (F y)

def measure (y : ℝ) :=
  if y<(west.middle:ℝ) then 3 else if y<(east.middle:ℝ) then 2 else 0

lemma classify {z : Box} (h : Box.Unit z) (he : ε<z.radius)
    (hs : s≤z.left ∨ z.right≤s) (hy : |y-(s:ℝ)|≤ε) :
    y<(z.middle:ℝ) ↔ s≤z.left := by
  rw [h.radius] at he
  rw [Box.middle_eq]
  constructor
  · intro hc
    exact hs.resolve_right fun hl => by
      linarith only [hc,he,(abs_le.mp hy).1,(Rat.cast_le (K:=ℝ)).mpr hl]
  intro hl
  linarith only [he,(abs_le.mp hy).2,(Rat.cast_le (K:=ℝ)).mpr hl]

lemma measured (h : Pair s b c) (he : ε<west.radius) (hy : |y-(s:ℝ)|≤ε) :
    Tally b c (measure y) := by
  have ht : west.radius<east.radius := by norm_num [west,east,Box.radius]
  obtain ⟨hw,hv⟩ := outside h.den
  rw [h.answer,count,measure]
  simp only [classify west_unit he hw hy,classify east_unit (he.trans ht) hv hy]

lemma limit (hw : Allows ε) : ε<west.radius := by
  obtain ⟨F,hF⟩ := hw
  obtain ⟨⟨b,c,h⟩,⟨b',c',h'⟩,_⟩ := four
  by_contra! he
  rw [west_unit.radius] at he
  have ho := (Rat.cast_lt (K:=ℝ)).mpr west_unit.ordered
  have hu := h.answer.mp (hF (y:=west.middle) h (by
    rw [Box.middle_eq,abs_le]
    constructor <;> linarith only [ho,he]))
  have hv := h'.answer.mp (hF (y:=west.middle) h' (by
    rw [Box.middle_eq,abs_le]
    constructor <;> linarith only [ho,he]))
  rw [distinguish.1] at hu
  rw [distinguish.2.1] at hv
  omega

theorem sharp : Allows ε ↔ ε<1/3124762110 := by
  have ht : west.radius=1/3124762110 := by norm_num [west,Box.radius]
  rw [←ht]
  exact ⟨limit,fun he => ⟨measure,fun h hy => measured h he hy⟩⟩

theorem binary_noise : Allows (1/(2:ℝ)^n) ↔ 32≤n := by
  rw [sharp,one_div_lt_one_div (by positivity) (by positivity)]
  constructor
  · intro hn
    by_contra! hh
    exact hn.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show n≤31 by omega)).trans
      (by norm_num))
  exact fun hn => lt_of_lt_of_le (by norm_num : (3124762110:ℝ)<2^32)
    (pow_le_pow_right₀ (by norm_num) hn)

end Reading
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
