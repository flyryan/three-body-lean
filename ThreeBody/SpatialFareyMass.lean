module

public import ThreeBody.SpatialFareySolver

/-! # How long a single endpoint can remain fixed -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}


lemma Bracket.extend (h : Bracket D d B) (he : D≤n) : Bracket n d B :=
  ⟨h.toUnit,h.u_bound.trans he,h.v_bound.trans he,h.floor,h.lo,h.hi⟩

lemma Bracket.left_gap (z : Bracket D d B) :
    (B.v:ℝ)<1/(d-B.left) := by
  have hv : 0<(B.v:ℝ) := by exact_mod_cast z.v
  have hu : 1≤(B.u:ℝ) := by exact_mod_cast z.u
  have hh : (B.v:ℝ)≤(B.u:ℝ)*B.v := le_mul_of_one_le_left hv.le hu
  have hr : d-(B.left:ℝ)<1/B.v := calc
    _ < (B.right:ℝ)-B.left := sub_lt_sub_right z.hi _
    _ = _ := z.toUnit.width
    _ ≤ _ := one_div_le_one_div_of_le hv hh
  rw [lt_div_iff₀ (sub_pos.mpr z.lo),mul_comm]
  exact (lt_div_iff₀ hv).mp hr

lemma Bracket.right_gap (z : Bracket D d B) :
    (B.u:ℝ)<1/(B.right-d) := by
  have hu : 0<(B.u:ℝ) := by exact_mod_cast z.u
  have hv : 1≤(B.v:ℝ) := by exact_mod_cast z.v
  have hh : (B.u:ℝ)≤(B.u:ℝ)*B.v := le_mul_of_one_le_right hu.le hv
  have hr : (B.right:ℝ)-d<1/B.u := calc
    _ < (B.right:ℝ)-B.left := sub_lt_sub_left z.lo _
    _ = _ := z.toUnit.width
    _ ≤ _ := one_div_le_one_div_of_le hu hh
  rw [lt_div_iff₀ (sub_pos.mpr z.hi),mul_comm]
  exact (lt_div_iff₀ hu).mp hr

/-- Without an input limit, a run replacing only one of the endpoints
must eventually cross the irrational boundary. -/
theorem Bracket.hold_left (z : Bracket D d B) (h : Diagram d a b c) :
    ∃ k m, Bracket m d (B.upper k) ∧ ((B.upper k).center:ℝ)<d := by
  obtain ⟨v,hv⟩ := exists_nat_gt (1/(d-B.left))
  let m := B.u+v+D
  have h₀ := z.extend (Nat.le_add_left D (B.u+v))
  let k := (seek (B.testU m) (width m) 0).1
  have ha := h₀.upper_valid h k (h₀.seekU h).1
  refine ⟨k,m,ha,upper_stops h _ (h₀.seekU h).2 ?_⟩
  have ht : (B.upper k).v<v := by exact_mod_cast ha.left_gap.trans hv
  change B.u+(B.upper k).v≤B.u+v+D
  omega

theorem Bracket.hold_right (z : Bracket D d B) (h : Diagram d a b c) :
    ∃ k m, Bracket m d (B.lower k) ∧ d<((B.lower k).center:ℝ) := by
  obtain ⟨u,hu⟩ := exists_nat_gt (1/(B.right-d))
  let m := u+B.v+D
  have h₀ := z.extend (Nat.le_add_left D (u+B.v))
  let k := (seek (B.testL m) (width m) 0).1
  have ha := h₀.lower_valid h k (h₀.seekL h).1
  refine ⟨k,m,ha,lower_stops h _ (h₀.seekL h).2 ?_⟩
  have ht : (B.lower k).u<u := by exact_mod_cast ha.right_gap.trans hu
  change (B.lower k).u+B.v≤u+B.v+D
  omega

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
