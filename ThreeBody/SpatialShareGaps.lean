module

public import ThreeBody.SpaceRaritySplitCount
public import ThreeBody.SpatialFareyWitness

/-! # Two exact fraction gaps around the exceptional-count cutoffs -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Reading
open Cut.Farey
variable {s p : ℚ} {b c x y ε : ℝ} {j n m : ℕ}

def west : Box := ⟨6919,16605,39206,94091⟩
def east : Box := ⟨39269,93779,4107,9808⟩

lemma west_unit : Box.Unit west := by
  constructor <;> decide

lemma east_unit : Box.Unit east := by
  constructor <;> decide

lemma step : west.right<east.left := by norm_num [Box.left,Box.right,east,west]

lemma outside (h : s.den≤100000) :
    (s≤west.left ∨ west.right≤s) ∧ (s≤east.left ∨ east.right≤s) := by
  constructor
  · by_contra! he
    exact absurd ((west_unit.gap he.1 he.2).trans h) (by decide)
  by_contra! he
  exact absurd ((east_unit.gap he.1 he.2).trans h) (by decide)

lemma brackets (h : Splits x y) :
    ((west.left:ℝ)<x ∧ x<west.right) ∧ ((east.left:ℝ)<y ∧ y<east.right) := by
  simp only [Box.left,Box.right,west,east,Rat.cast_div,Rat.cast_natCast]
  refine ⟨⟨lt_trans ?_ h.first.1,lt_trans h.first.2 ?_⟩,
    ⟨lt_trans ?_ h.second.1,lt_trans h.second.2 ?_⟩⟩ <;> norm_num

/-- Number of exceptional real values of the heaviest mass. -/
def count (s : ℚ) : ℕ :=
  if s≤west.left then 3 else if s≤east.left then 2 else 0

lemma rule (h : Splits x y) (hs : s.den≤100000) :
    countAt x y s=count s := by
  obtain ⟨hw,he⟩ := outside hs
  obtain ⟨⟨hl,hr⟩,⟨hl',hr'⟩⟩ := brackets h
  unfold count
  split
  · rename_i ht
    exact ite_eq_left ((Rat.cast_le.mpr ht).trans_lt hl)
  rename_i ht
  have hx := hr.trans_le (Rat.cast_le.mpr (hw.resolve_left ht))
  rw [countAt,ite_eq_right hx.not_gt]
  by_cases hy : s≤east.left
  · rw [ite_eq_left hy,ite_eq_left ((Rat.cast_le.mpr hy).trans_lt hl')]
  rw [ite_eq_right hy]
  have hz := hr'.trans_le (Rat.cast_le.mpr (he.resolve_left hy))
  rw [ite_eq_right hz.not_gt,ite_eq_right hz.ne']

end Reading
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
