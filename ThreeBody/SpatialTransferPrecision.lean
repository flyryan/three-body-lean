module

public import ThreeBody.SpatialTransferDecode

/-! # The sharp share error for determining the least sufficient index -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

/-- The midpoint is one admissible reading for both neighbouring shares. -/
lemma midpoint (hn : 0<n) (he : 1/(2*(n:ℝ))≤e) :
    ∃ y : ℝ, |y-part n j|≤e ∧ |y-part n (j+1)|≤e := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hi : 0<1/(2*(n:ℝ)) := by positivity
  refine ⟨part n j+1/(2*(n:ℝ)),?_,?_⟩
  · rw [add_sub_cancel_left,abs_of_pos hi]
    exact he
  rw [steps,add_sub_add_left_eq_sub,show 1/(2*(n:ℝ))-1/(n:ℝ)= -(1/(2*(n:ℝ))) by
    field_simp
    ring,abs_neg,abs_of_pos hi]
  exact he

/-- Known integer total of the two lighter masses. The decoder may use any function
of one reading. Its task is to decide the exact least sufficient order, for all splits. -/
theorem precision (h : Best k) (hq : onset k<q) (hg : 0<G) :
    ∀ᶠ n in atTop, ∀ e : ℝ, Reads G q n e ↔ e<1/(2*(n:ℝ)) := by
  filter_upwards [transfer h hq hg] with n hn
  obtain ⟨hp,j,M,P,_,_,_,_,hm,ht,h₁,h₂⟩ := hn
  intro e
  refine ⟨?_,reads_small hp⟩
  rintro ⟨d,hd⟩
  by_contra! he
  obtain ⟨y,hu,hv⟩ := midpoint (j:=j) hp he
  have a := unique_order h₁ (hd _ _ _ hm hu)
  have b := unique_order h₂ (hd _ _ _ ht hv)
  omega

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
