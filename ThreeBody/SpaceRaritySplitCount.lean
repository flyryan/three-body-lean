module

public import ThreeBody.SpaceRaritySplitData

/-! # Intrinsic count and uniqueness of both critical splits -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

/-- Number of exceptional masses as a function of the smaller share. -/
def countAt (x y s : ℝ) : ℕ :=
  if s<x then 3 else if s<y then 2 else if s=y then 1 else 0

namespace Splits
variable {x y b c u v : ℝ} {A B : Finset ℝ}

theorem count (h : Splits x y) (hb : 0<b) (hc : 0<c) (j : ListAt (parameter b c) A B) :
    (A∪B).card=countAt x y (lighter b c) := by
  unfold countAt
  split
  next hl =>
    obtain ⟨a,m,r,ha,hm,ht⟩ := h.three hb hc hl
    obtain ⟨rfl,rfl⟩ := ht.unique j
    simp [ha.ne,hm.ne,(ha.trans hm).ne]
  next hl =>
    split
    next hu =>
      obtain ⟨a,r,ha,ht⟩ := h.two hb hc (le_of_not_gt hl) hu
      obtain ⟨rfl,rfl⟩ := ht.unique j
      simp [ha.ne]
    next hu =>
      split
      next he =>
        obtain ⟨a,ht⟩ := h.one hb hc he
        obtain ⟨rfl,rfl⟩ := ht.unique j
        simp
      next he =>
        obtain ⟨rfl,rfl⟩ := (h.none hb hc (lt_of_le_of_ne (le_of_not_gt hu) (Ne.symm he))).unique j
        simp

lemma sample (h : Splits x y) (g : Splits u v) {s : ℝ} (hl : 0<s) (hu : s<1/2) :
    countAt x y s=countAt u v s := by
  obtain ⟨A,B,hA⟩ := catalogue (parameter s (1-s))
  have hh : 0<1-s := by linarith only [hu]
  have he := (h.count hl hh hA).symm.trans (g.count hl hh hA)
  rwa [lighter,min_eq_left (by linarith only [hu]),add_sub_cancel,div_one] at he

lemma ordered (h : Splits x y) (g : Splits u v) : u≤x := by
  by_contra! hn
  have ht := h.bounds.2.1
  have he := h.sample g h.bounds.1 (ht.trans h.bounds.2.2)
  simp [countAt,ht,hn] at he

/-- The physical counts themselves uniquely determine both cutoffs. -/
theorem unique (h : Splits x y) (g : Splits u v) : x=u ∧ y=v := by
  have he := h.sample g (h.bounds.1.trans h.bounds.2.1) h.bounds.2.2
  have hf : countAt u v y=1 := by
    rw [←he]
    simp [countAt,h.bounds.2.1.not_gt]
  refine ⟨le_antisymm (g.ordered h) (h.ordered g),?_⟩
  unfold countAt at hf
  split_ifs at hf <;> first | contradiction | assumption

end Splits

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
