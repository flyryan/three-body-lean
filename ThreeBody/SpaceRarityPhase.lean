module

public import ThreeBody.SpaceRarityTransition

/-! # The original mass units and rational rounding -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning Locator
namespace Diagram
variable {d a b c : ℝ}

theorem read {M : Masses} (h : Diagram d a b c)
    (hs : 59*M.m₂=41*M.m₃) (hm : M.m₃≤M.m₁) :
    (price M 16 ↔ ratio M<d) ∧
    (price M 18 ↔ d≤ratio M ∧ ratio M≠a ∧ ratio M≠b ∧ ratio M≠c) ∧
    (price M 19 ↔ ratio M=b) ∧
    (price M 20 ↔ ratio M=a ∨ ratio M=c) := by
  have hh : heaviest M=M := by
    rw [heaviest,ite_eq_left ⟨by linarith only [hs,hm,M.h₃],hm⟩]
  simpa only [hh] using h.prices (M:=M) (by rw [hh]; exact shares hs)

theorem affordable {M : Masses} {q : ℚ} (h : Diagram d a b c)
    (hk : curvature (heaviest M)=Cut.K) (hr : ratio (heaviest M)=q) :
    (price M 16 ↔ (q:ℝ)<d) ∧ (price M 18 ↔ d≤(q:ℝ)) := by
  obtain ⟨hl,hu,_⟩ := h.prices hk
  obtain ⟨x,y,z⟩ := h.special.real_only q
  rw [hr] at hl hu
  refine ⟨hl,hu.trans ⟨And.left,fun hd => ?_⟩⟩
  exact ⟨hd,Ne.symm x,Ne.symm y,Ne.symm z⟩

theorem transition_is_eighteen {M : Masses} (h : Diagram d a b c)
    (hk : curvature (heaviest M)=Cut.K) (hr : ratio (heaviest M)=d) : price M 18 := by
  obtain ⟨_,j,k,l⟩ := h.order
  exact (h.prices hk).2.1.mpr (by rw [hr]; exact
    ⟨le_rfl,j.ne,(j.trans k).ne,((j.trans k).trans l).ne⟩)

theorem rounding {M : Masses} {q : ℚ} (h : Diagram d a b c)
    (hk : curvature (heaviest M)=Cut.K) (hr : ratio (heaviest M)=q) :
    (q≤Cut.qi → price M 16) ∧ (Cut.qo≤q → price M 18) := by
  obtain ⟨hl,hu⟩ := h.affordable hk hr
  exact ⟨fun i => hl.mpr ((show (q:ℝ)≤Cut.qi by exact_mod_cast i).trans_lt h.threshold.1),
    fun i => hu.mpr (h.threshold.2.le.trans (by exact_mod_cast i))⟩

end Diagram

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
