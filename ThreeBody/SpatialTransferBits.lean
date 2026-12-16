module

public import ThreeBody.SpatialTransferLast

/-! # Every finite binary prefix at the last split also fits a rational split to its right -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

/-- The first n binary places, choosing the terminating expansion at dyadic arguments. -/
def digits (s : ℝ) (n : ℕ) := ⌊(2:ℝ)^n*s⌋₊

lemma interval (hs : 0<s) (n : ℕ) :
    ∃ b, s<b ∧ ∀ t, s≤t → t<b → digits t n=digits s n := by
  let r : ℝ := 2^n
  have hr : 0<r := by positivity
  refine ⟨((digits s n:ℝ)+1)/r,(lt_div_iff₀' hr).mpr (Nat.lt_floor_add_one (r*s)),?_⟩
  intro t ht hu
  have hp := mul_pos hr (hs.trans_le ht)
  rw [digits,Nat.floor_eq_iff hp.le]
  exact ⟨(Nat.floor_le (mul_pos hr hs).le).trans (mul_le_mul_of_nonneg_left ht hr.le),
    (lt_div_iff₀' hr).mp hu⟩

lemma digits_interval (hs : Room s) (N : ℕ) :
    ∃ b, s<b ∧ b≤1/2 ∧ ∀ t, s≤t → t<b → ∀ i<N, digits t i=digits s i := by
  induction N with
  | zero => exact ⟨1/2,hs.2,le_rfl,by simp⟩
  | succ N ih =>
    obtain ⟨b,hb,hc,hf⟩ := ih
    obtain ⟨a,ha,hg⟩ := interval hs.pos N
    refine ⟨min a b,lt_min ha hb,(min_le_right _ _).trans hc,?_⟩
    intro t ht hu i hi
    obtain ⟨hx,hy⟩ := lt_min_iff.mp hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact hf t ht hy i hi
    exact hg t ht hx

lemma rational_digits (hs : Room s) (N : ℕ) (he : 0<e) :
    ∃ z : ℚ, s<z ∧ (z:ℝ)<s+e ∧ Room z ∧ ∀ i<N, digits z i=digits s i := by
  obtain ⟨b,hb,hc,hf⟩ := digits_interval hs N
  obtain ⟨z,hz,hu⟩ := exists_rat_btwn (lt_min hb (lt_add_of_pos_right s he))
  obtain ⟨ht,hv⟩ := lt_min_iff.mp hu
  exact ⟨z,hz,hv,⟨hs.1.trans hz,ht.trans_le hc⟩,hf z hz.le ht⟩

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
