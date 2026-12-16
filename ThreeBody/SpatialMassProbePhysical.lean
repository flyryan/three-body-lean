module

public import ThreeBody.SpatialMassProbeFence

/-! # The same proof covers every gravity and any common mass unit -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

open Transfer (part)
variable {l u : ℕ}

lemma Fence.both (g : Fence q n l u) (hm : ratio (heaviest M)=q)
    (hx : fractionOf M=part n j) :
    (price M 16 ↔ j<l ∨ u<j) ∧ (price M 18 ↔ l≤j ∧ j≤u) := by
  refine ⟨?_,g.indices hm hx⟩
  obtain ⟨s,t,h,_⟩ := g.marks
  have ha : ¬price M 18 ↔ j<l ∨ u<j := by rw [g.indices hm hx];omega
  rw [←ha,(h.physical hm).1,(h.physical hm).2,not_and_or,not_le,not_le]

lemma read_masses (hn : 0<n) (hj : 2*j≤n) (hw : 0<w) (hq : 1≤q)
    (ha : M.m₁=q*((n:ℝ)*w)) (hb : M.m₂=(j:ℝ)*w)
    (hc : M.m₃=((n-j:ℕ):ℝ)*w) :
    ratio (heaviest M)=q ∧ fractionOf M=part n j := by
  have hv : j≤n-j := by omega
  have hs : M.m₂≤M.m₃ := by
    rw [hb,hc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) hw.le
  have he : M.m₂+M.m₃=(n:ℝ)*w := by
    rw [hb,hc,←add_mul,←Nat.cast_add,Nat.add_sub_of_le (show j≤n by omega)]
  have hp : M.m₃≤M.m₁ := by
    rw [ha,←he]
    exact (le_add_of_nonneg_left M.h₂.le).trans
      (le_mul_of_one_le_left (add_pos M.h₂ M.h₃).le hq)
  have hh : heaviest M=M := by
    rw [heaviest,ite_eq_left (show M.m₂≤M.m₁ ∧ M.m₃≤M.m₁ from ⟨hs.trans hp,hp⟩)]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [fractionOf,hh,ratio,ha,lighter,min_eq_left hs,he,hb,part]
  exact ⟨mul_div_cancel_right₀ _ (mul_pos hn' hw).ne',
    mul_div_mul_right _ _ hw.ne'⟩

theorem Fence.all_masses (g : Fence q n l u) (hj : 2*j≤n) (hw : 0<w) (hq : 1≤q)
    (ha : M.m₁=q*((n:ℝ)*w)) (hb : M.m₂=(j:ℝ)*w)
    (hc : M.m₃=((n-j:ℕ):ℝ)*w) :
    (price M 16 ↔ j<l ∨ u<j) ∧ (price M 18 ↔ l≤j ∧ j≤u) := by
  obtain ⟨hm,hx⟩ := read_masses g.positive hj hw hq ha hb hc
  exact g.both hm hx

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
