module

public import ThreeBody.SpaceRarityQuestions

/-! # No single rational polynomial sign can replace the two tests -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Polynomial
variable {d a b c : ℝ}

lemma tone_mul {x y : ℝ} (hx : 0<x) : tone (x*y)=tone y := by
  have h : x*y<0 ↔ y<0 := ⟨fun j => lt_of_not_ge (fun k => j.not_ge (mul_nonneg hx.le k)),
    mul_neg_of_pos_of_neg hx⟩
  simp only [tone,mul_pos_iff_of_pos_left hx,h]

lemma odd_match {g : ℚ[X]} (hg : ¬thresholdPoly∣g) {n : ℕ} (hn : Odd n)
    {z : ℝ} (hz : z≠0) :
    ∃ u : ℚ, (u:ℝ)∈Ioo (59/100:ℝ) 2 ∧ signAt (thresholdPoly^n*g) u=tone z := by
  obtain ⟨u,v,hu,hv,h₁,h₂⟩ := mixed_signs hg hn
  rcases lt_or_gt_of_ne hz with ha|ha
  · exact ⟨v,hv,by simp only [signAt,tone,h₂,ha,h₂.not_gt,ha.not_gt,↓reduceIte]⟩
  exact ⟨u,hu,by simp only [signAt,tone,h₁,ha,↓reduceIte]⟩

/-- Even an arbitrarily high degree cannot encode the full classification
in the sign of a single rational polynomial. -/
theorem fooled (h : Diagram d a b c) (f : ℚ[X]) :
    ∃ u v : ℚ, 59/100≤(u:ℝ) ∧ (u:ℝ)<d ∧ d<(v:ℝ) ∧ signAt f u=signAt f v := by
  have hd : 0<d := by linarith [h.order.1]
  by_cases hf : f=0
  · obtain ⟨u,v,hu,h₁,h₂,_⟩ := near h (P:=fun _ => True) (by simp)
    exact ⟨u,v,hu,h₁,h₂,by simp [hf,signAt]⟩
  obtain ⟨n,g,rfl,hg⟩ := split_power f hf
  have he := coprime_value hg hd (at_cut h)
  obtain ⟨u,v,hu,h₁,h₂,⟨hu₁,_⟩,hv₁,hv₂⟩ := near h (unchanged he)
  have hz := rational_value (hd.trans h₂)
  rcases Nat.even_or_odd n with hn|hn
  · refine ⟨u,v,hu,h₁,h₂,?_⟩
    unfold signAt
    rw [map_mul,map_mul,map_pow,map_pow,tone_mul (hn.pow_pos (rational_value
      (show 0<(u:ℝ) by linarith))),tone_mul (hn.pow_pos hz)]
    exact hu₁.trans hv₁.symm
  have hn₁ : aeval (v:ℝ) (thresholdPoly^n*g)≠0 := by
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hz) hv₂
  obtain ⟨w,hw,hc⟩ := odd_match hg hn hn₁
  exact ⟨w,v,hw.1.le,by linarith [h.order.1,hw.2],h₂,hc⟩

theorem needs_two (h : Diagram d a b c) {s : Finset ℚ[X]} (law : Distinguishes d s) :
    2≤s.card := by
  by_contra! hn
  obtain ⟨p,hp,_⟩ := needs_degree h law
  obtain ⟨u,v,hu,h₁,h₂,he⟩ := fooled h p
  obtain ⟨q,hq,h₃⟩ := law u v hu h₁ h₂
  have hi : q=p := Finset.card_le_one.mp (by omega : s.card≤1) q hq p hp
  exact h₃ (hi.symm ▸ he)

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
