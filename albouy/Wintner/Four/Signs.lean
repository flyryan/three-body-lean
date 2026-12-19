module

public import Four.Relation

/-! Opposite signs of the affine relation force equal magnitudes. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row Label F} {m c : Label → F}
  {i j k l : Label}

theorem Partners.nowhere_zero (p : Partners m c) (g : Depend D q c)
    (w : Apart q) (m₀ : ∀ i, 0 < m i) (v : ∃ j, c j ≠ 0) (i) : c i ≠ 0 := by
  intro hi
  obtain ⟨j,hj⟩ := v
  obtain ⟨k,l,h⟩ := All.extend (show i≠j from fun e => hj (e ▸ hi))
  have a := g.more w h hi hj
  have b := g.more w h.last hi hj
  have eq := g.balance
  rw [h.sum,hi,zero_add] at eq
  have ne : c k + c l ≠ 0 := fun e => hj (by rwa [e,add_zero] at eq)
  have f := p h a b ne
  rw [hi,zero_mul] at f
  exact mul_ne_zero hj (m₀ _).ne' f.symm

theorem Partners.opposite (p : Partners m c) (s : ∑ i, c i = 0) (m₀ : ∀ i, 0 < m i)
    (n : ∀ i, c i ≠ 0) (a : 0 < c i) (b : c j < 0) : c j = -c i := by
  obtain ⟨k,l,h⟩ := All.extend (show i ≠ j by rintro rfl; exact (not_lt.mpr a.le) b)
  have e : c k+c l = 0 := by
    by_contra bad
    exact (ne_of_gt ((mul_neg_of_neg_of_pos b (m₀ i)).trans (mul_pos a (m₀ j))))
      (p h (n k) (n l) bad)
  rw [h.sum,e,add_zero] at s
  exact eq_neg_of_add_eq_zero_right s

theorem signs (s : ∑ i, c i = 0) (n : ∀ i, c i ≠ 0) :
    ∃ i j, 0 < c i ∧ c j < 0 := by
  have pos : ∃ i, 0 < c i := by
    by_contra! h
    exact (Finset.sum_neg (s:=Finset.univ) (fun i _ => lt_of_le_of_ne (h i) (n i))
      Finset.univ_nonempty).ne s
  have neg : ∃ j, c j < 0 := by
    by_contra! h
    exact (Finset.sum_pos (s:=Finset.univ) (fun i _ => lt_of_le_of_ne (h i) (n i).symm)
      Finset.univ_nonempty).ne' s
  obtain ⟨i,x⟩ := pos
  obtain ⟨j,y⟩ := neg
  exact ⟨i,j,x,y⟩

theorem Partners.two_pairs (p : Partners m c) (s : ∑ i, c i = 0) (m₀ : ∀ i, 0 < m i)
    (n : ∀ i, c i ≠ 0) :
    ∃ i j k l, All i j k l ∧ c k = c i ∧ c j = -c i ∧ c l = -c i := by
  obtain ⟨i,j,a,b⟩ := signs s n
  obtain ⟨k,l,h⟩ := All.extend (show i ≠ j by rintro rfl; exact (not_lt.mpr a.le) b)
  have e := p.opposite s m₀ n a b
  have eq := s
  rw [h.sum,e] at eq
  rcases lt_or_gt_of_ne (n k) with t|t
  · have g := p.opposite s m₀ n a t
    exact ⟨i,j,l,k,h.last,by linear_combination eq - g,e,g⟩
  have g := p.opposite s m₀ n t b
  exact ⟨i,j,k,l,h,by linear_combination g - e,e,by linear_combination eq - g + e⟩

end Four
