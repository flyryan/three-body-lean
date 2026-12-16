module

public import ThreeBody.SpaceRarityThree
public import ThreeBody.SpaceRarityRoom

/-! # The ratios underlying the two obstructions -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator
variable {k q t b c G : ℝ}

/-- Any split with this invariant and any gravity can be chosen. -/
theorem set_ratio (hb : 0<b) (hc : 0<c) (hg : 0<G) (hq : 1≤q)
    (hk : 1+b*c/(b-c)^2=k) :
    ∃ M : Masses, M.m₁=q*(b+c) ∧ M.m₂=b ∧ M.m₃=c ∧ M.G=G ∧
      heaviest M=M ∧ curvature M=k ∧ ratio M=q := by
  have h₁ := add_pos hb hc
  let M : Masses := ⟨q*(b+c),b,c,G,mul_pos (zero_lt_one.trans_le hq) h₁,hb,hc,hg⟩
  refine ⟨M,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have hp : M.m₂≤M.m₁ ∧ M.m₃≤M.m₁ := by
      change b≤q*(b+c) ∧ c≤q*(b+c)
      constructor <;> linarith only [hb,hc,le_mul_of_one_le_left h₁.le hq]
    rw [heaviest,ite_eq_left hp]
  · rw [split_eq]; exact hk
  exact mul_div_cancel_right₀ _ h₁.ne'

lemma split (hk : 1<k) : ∃ b c : ℝ, 0<b ∧ 0<c ∧ 1+b*c/(b-c)^2=k := by
  let z := Real.sqrt (4*k-3)
  have h : z^2=4*k-3 := Real.sq_sqrt (by linarith)
  have hp : 1<z := by
    have hz : 0≤z := Real.sqrt_nonneg _
    nlinarith
  refine ⟨(z+1)/2,(z-1)/2,by linarith,by linarith,?_⟩
  rw [show (z+1)/2-(z-1)/2=1 by ring,one_pow,div_one]
  nlinarith

theorem provide (hk : 1<k) (hq : 1≤q) :
    ∃ M, curvature (heaviest M)=k ∧ ratio (heaviest M)=q := by
  obtain ⟨b,c,hb,hc,he⟩ := split hk
  obtain ⟨M,_,_,_,_,hm,hs,hr⟩ := set_ratio hb hc zero_lt_one hq he
  exact ⟨M,by rwa [hm],by rwa [hm]⟩

theorem still_cost (ht : zero k rock t) : costs k 20 (reading k t) := by
  obtain ⟨M,hk,hr⟩ := provide ht.1.curve (by linarith only [ht.1.toZone.heavy])
  exact ⟨M,hk,hr,ht.1.toZone.twenty hk hr ht.2⟩

lemma slide_unique (h : zero k slide t) {u : ℝ} (g : zero k slide u) : t=u := by
  rcases lt_trichotomy t u with l|l|l
  · exact (no_second negative h.1 g.1 l h.2 g.2).elim
  · exact l
  exact (no_second negative g.1 h.1 l g.2 h.2).elim

lemma moving_ratio (h : costs k 19 q) : ∃ v, zero k slide v ∧ q=reading k v := by
  obtain ⟨M,rfl,rfl,p⟩ := h
  obtain ⟨hk,v,hv,hm⟩ := rising p
  have hz := slide_member hk (offset_pos _) hv hm
  exact ⟨v,hz,(ratio_eq _).trans
    (recover_eq hk (offset_pos _) hv).symm |>.trans
      (recover_eq hk hz.1.toZone.pressure.1 hz.1.toZone.room)⟩

lemma still_ratio (h : costs k 20 q) : ∃ v, zero k rock v ∧ q=reading k v := by
  obtain ⟨M,rfl,rfl,p⟩ := h
  obtain ⟨hk,v,hv,hm⟩ := rest p
  have hz := rock_member hk (offset_pos _) hv hm
  exact ⟨v,hz,(ratio_eq _).trans
    (recover_eq hk (offset_pos _) hv).symm |>.trans
      (recover_eq hk hz.1.toZone.pressure.1 hz.1.toZone.room)⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
