module

public import ThreeBody.SpaceRarityOneSign

/-! # One polynomial sign suffices at the sharp rational split -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning Locator
namespace Cut

theorem Break.sign {r s : ℝ} (h : Break r) (hs : 0<s) (hu : s≤1) :
    0<Place.Strip.evaluate s Certificate.transition ↔ s<r := by
  refine Place.Strip.price_sign (a:=Certificate.transition.tail) (b:=Certificate.transition.headD 0)
    ?_ ?_ h.positive h.small.le h.algebraic hs hu
  · decide +kernel
  · decide +kernel

/-- Exact rational-input computation for the lighter split 41 to 59.
The input is the heavy mass divided by the sum of the lighter masses. -/
def quick (q : ℚ) : ℕ :=
  if 11<q ∧ 0<Place.Strip.evaluate (11/q) Certificate.transition then 18 else 16

theorem test {d a b c : ℝ} (h : Diagram d a b c) (q : ℚ) :
    quick q=18 ↔ d<(q:ℝ) := by
  unfold quick
  have ht := h.order.1
  by_cases hq : 11<q
  · have he := Place.Strip.map_evaluate (Rat.castHom ℝ) (11/q) Certificate.transition
    simp only [map_div₀,map_ofNat,Rat.coe_castHom] at he
    obtain ⟨r,j⟩ := exists_break
    have hu : Diagram (11/r) a b c := ⟨j.bounds,h.special,fun hk => j.short_iff hk⟩
    have h₁ : 11<(q:ℝ) := by exact_mod_cast hq
    have h₂ : 0<(q:ℝ) := by linarith
    have hx : 11/(q:ℝ)≤1 := (div_le_iff₀ h₂).mpr (by linarith)
    have hy := j.sign (div_pos (by norm_num) h₂) hx
    have hv : 0<Place.Strip.evaluate (11/q) Certificate.transition ↔ d<(q:ℝ) := by
      rw [←Rat.cast_pos (K:=ℝ),he,hy,(h.unique hu).1,div_lt_iff₀ h₂,div_lt_iff₀ j.positive,
        mul_comm r]
    simp [hq,hv]
  have hl : (q:ℝ)≤11 := by exact_mod_cast not_lt.mp hq
  simp [hq,show ¬d<(q:ℝ) by linarith]

theorem quick_ok {M : Masses} {q : ℚ} (hk : curvature (heaviest M)=K)
    (hr : ratio (heaviest M)=q) : price M (quick q) := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  have hv := h.rational hk hr
  rcases lt_or_gt_of_ne (h.irrational q).1 with hd|hd
  · rw [(test h q).mpr hd]
    exact hv.2.mpr hd
  have hn := mt (test h q).mp hd.not_gt
  have he : quick q=16 := by
    unfold quick at hn ⊢
    split
    · rename_i hq
      exact (hn (ite_eq_left hq)).elim
    rfl
  rw [he]
  exact hv.1.mpr hd

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
