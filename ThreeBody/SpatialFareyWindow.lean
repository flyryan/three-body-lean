module

public import ThreeBody.SpatialFareyRational

/-! # Restricting the interval to the ratios for a specified order -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


variable {e : ℚ}

def window (D : ℕ) (p e : ℚ) (n : ℕ) : ℚ × ℚ :=
  let B := (solve D).1
  let x := max (59/100) (p-e)
  if n=16 then (x,min B.left (p+e))
  else if n=18 then (max x B.right,p+e)
  else (1,0)

lemma start_nonneg (D : ℕ) (p e : ℚ) (n : ℕ) : 0≤(window D p e n).1 := by
  have hx : 0≤max (59/100:ℚ) (p-e) := le_max_of_le_left (by norm_num)
  simp only [window]
  split
  · exact hx
  split
  · exact le_max_of_le_left hx
  exact zero_le_one

lemma physical (hg : 0<G) :
    (∃ M, Input G q M) ↔ 59/100≤q := by
  constructor
  · rintro ⟨M,hM⟩
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa using hM.bounds
  exact fun h => input_exists hg (by simpa using (Rat.cast_le (K:=ℝ)).mpr h)

lemma options (hM : Input G q M) (hn : price M n) : n=16 ∨ n=18 := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  rcases lt_or_gt_of_ne (h.irrational q).1.symm with hl|hr
  · exact Or.inl (unique_order hn ((h.rational hM.shape.1 hM.shape.2).1.mpr hl))
  exact Or.inr (unique_order hn ((hM.exact h).mpr hr))

lemma window_ok (hd : 0<D) (hg : 0<G) (hq : q.den≤D) :
    (window D p e n).1≤q ∧ q≤(window D p e n).2 ↔
      |p-q|≤e ∧ ∃ M, Input G q M ∧ price M n := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  have hb := ready hd h
  have hh : |p-q|≤e ↔ p-e≤q ∧ q≤p+e := by
    rw [abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [hh]
  simp only [window]
  split
  · subst n
    simp only [max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨hf,hl⟩,hu,hr⟩
      obtain ⟨M,hM⟩ := (physical hg).mpr hf
      exact ⟨⟨hl,hr⟩,M,hM,(h.rational hM.shape.1 hM.shape.2).1.mpr ((hb.smaller hq).mpr hu)⟩
    rintro ⟨⟨hl,hr⟩,M,hM,ha⟩
    exact ⟨⟨(physical hg).mp ⟨M,hM⟩,hl⟩,
      (hb.smaller hq).mp ((h.rational hM.shape.1 hM.shape.2).1.mp ha),hr⟩
  rename_i hx
  split
  · subst n
    simp only [max_le_iff]
    constructor
    · rintro ⟨⟨⟨hf,hl⟩,hu⟩,hr⟩
      obtain ⟨M,hM⟩ := (physical hg).mpr hf
      exact ⟨⟨hl,hr⟩,M,hM,(hM.exact h).mpr ((hb.larger hq).mpr hu)⟩
    rintro ⟨⟨hl,hr⟩,M,hM,ha⟩
    exact ⟨⟨⟨(physical hg).mp ⟨M,hM⟩,hl⟩,(hb.larger hq).mp ((hM.exact h).mp ha)⟩,hr⟩
  rename_i hy
  constructor
  · rintro ⟨h₁,h₂⟩
    exact absurd (h₁.trans h₂) (by norm_num : ¬ (1:ℚ)≤0)
  rintro ⟨_,M,hM,ha⟩
  exact False.elim (hy ((options hM ha).resolve_left hx))

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
