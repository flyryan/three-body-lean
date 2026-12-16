module

public import ThreeBody.SpaceRarityRoom

/-! # Ordering the implicit means by exact endpoint signs -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set
variable {k t a b : ℝ}

lemma Zone.ordered (h : Zone k t) (ha : Positive k t a) (hb : Positive k t b)
    (he : along k t a<along k t b) : a<b := by
  have hg := h.branch.trans (gap_lower h ha hb)
  have hd := sub_neg.mpr he
  rw [along_sub h] at hd
  exact sub_neg.mp (neg_of_mul_neg_left hd hg.le)

namespace Slice

/-- Exact endpoints recovered from an integer interval. -/
def value (i : ℤ) : ℝ := i / (Band.unit:ℝ)
def pinned (i : ℤ) : Band := ⟨i,i⟩

variable {A T D : Band}

lemma pin (i : ℤ) : (pinned i).contains (value i) := by
  simp only [pinned,value,Band.contains,div_mul_cancel₀ _ Band.unit_pos.ne',le_refl,and_self]

lemma limits (A : Band) (a : ℝ) :
    A.contains a ↔ a ∈ Icc (value A.lo) (value A.hi) := by
  rw [Band.contains,mem_Icc,value,value,div_le_iff₀ Band.unit_pos,le_div_iff₀ Band.unit_pos]

lemma monotone : StrictMono value := by
  intro i j he
  exact div_lt_div_of_pos_right (by exact_mod_cast he) Band.unit_pos

lemma upper (h : A.contains a) (hb : A.below=true) : a<0 := by
  by_contra! hn
  rw [Band.not_below h hn] at hb
  contradiction

lemma lower (h : A.contains a) (hb : A.above=true) : 0<a := by
  by_contra! hn
  rw [Band.not_above h hn] at hb
  contradiction

lemma within (h : A.contains a) (hl : 0≤A.lo) (hr : 32*A.hi≤Band.unit) :
    a∈Icc 0 (1/32:ℝ) := by
  have hp : (0:ℝ)≤A.lo := by exact_mod_cast hl
  have hq : (32:ℝ)*A.hi≤Band.unit := by exact_mod_cast hr
  constructor
  · exact nonneg_of_mul_nonneg_left (hp.trans h.1) Band.unit_pos
  apply le_of_mul_le_mul_right _ Band.unit_pos
  linarith only [hq,h.2]

def field (A T D : Band) := bscale A (bshare A T D) T D
def offset (A T D : Band) := bpress A (bshare A T D) T

lemma field_ok (ha : A.contains a) (ht : T.contains t) (hd : D.contains (k*t))
    (he : 0<(bden T D).lo) : (field A T D).contains (along k t a) :=
  scale_ok ha (share_ok ha ht hd he) ht hd

lemma offset_ok (ha : A.contains a) (ht : T.contains t) (hd : D.contains (k*t))
    (he : 0<(bden T D).lo) : (offset A T D).contains (pressAt k t a) :=
  press_ok ha (share_ok ha ht hd he) ht

end Slice
end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
