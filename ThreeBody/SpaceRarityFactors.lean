module

public import ThreeBody.SpaceRarityRatioPoly

/-! # The two roots force the same polynomial factor -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Polynomial

theorem positive_root {x : ℝ} (hx : 0<x) (he : aeval x thresholdPoly=0) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree=29 := by
  rw [threshold_value hx.ne'] at he
  have hh := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx.ne')
  have ha := Place.Strip.exact_degree (l:=Certificate.transition) (p:=151)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ h₀ => (Certificate.twenty_nine h₀).trans (by rw [Certificate.counts.1])) hh
  have ht := exchange_degree (div_ne_zero (by norm_num) hx.ne') ha.1
  rw [div_div_cancel₀ (by norm_num),ha.2,Certificate.counts.1] at ht
  exact ht

lemma coprime_value {g : ℚ[X]} (hg : ¬thresholdPoly∣g) {x : ℝ}
    (hx : 0<x) (hz : aeval x thresholdPoly=0) : aeval x g≠0 := by
  intro he
  have h := associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ x hz) nonzero
    (by rw [threshold_degree,(positive_root hx hz).2])
  exact hg (h.symm.dvd.trans (minpoly.dvd ℚ x he))

lemma rational_value {q : ℚ} (hq : 0<(q:ℝ)) : aeval (q:ℝ) thresholdPoly≠0 := by
  intro he
  have hm : (minpoly ℚ (q:ℝ)).natDegree=1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨q,rfl⟩
  have hn := (positive_root hq he).2
  omega

theorem split_power (f : ℚ[X]) (hf : f≠0) :
    ∃ (n : ℕ) (g : ℚ[X]), f=thresholdPoly^n*g ∧ ¬thresholdPoly∣g := by
  by_cases hd : thresholdPoly∣f
  · obtain ⟨u,hu⟩ := hd
    have hn : u≠0 := fun he => hf (by rw [hu,he,mul_zero])
    have hl : u.natDegree < f.natDegree := by
      rw [hu,natDegree_mul nonzero hn,threshold_degree]
      omega
    obtain ⟨n,g,he,hg⟩ := split_power u hn
    exact ⟨n+1,g,by rw [hu,he,pow_succ',mul_assoc],hg⟩
  exact ⟨0,f,by rw [pow_zero,one_mul],hd⟩
termination_by f.natDegree

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
