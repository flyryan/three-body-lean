module

public import ThreeBody.SizeCeiling

/-! # Bounds on displacement and accumulated kinetic energy using only the initial state and a time limit -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

def allowance (c i j e T : ℝ) := c*(1+c*T)*i + |e| * T - j

namespace RegularPart
variable (H : RegularPart D T P)
include H

lemma energy (ht : t ∈ Ico 0 T) : P.h D t = P.h D 0 := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (P.h D) 0 s := by
    have he := ((H.flow s ⟨hs.1,hs.2.trans_lt ht.2⟩).energy).div_const 2
    simp only [one_mul,Euler.soft_zero,zero_div] at he
    apply he.congr_of_eventuallyEq
    exact Eventually.of_forall fun r => by unfold Path.h;ring
  exact constant_of_has_deriv_right_zero (f := P.h D) (a := 0) (b := t)
    (fun a ha => (h a ha).continuousAt.continuousWithinAt)
    (fun a ha => (h a (Ico_subset_Icc_self ha)).hasDerivWithinAt) t (right_mem_Icc.mpr ht.1)

lemma spent_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt (P.spent D 0) (P.energy2 t/2) t := by
  convert! (H.flow t ht).radial.sub ((hasDerivAt_id' t).const_mul (P.h D 0)) using 1
  rw [Dynamics.rate,Euler.matrix_zero,D.force_self (regular_rank (H.rank _ ht)),← H.energy ht,Path.h]
  ring

theorem chord {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) (hab : a < b) :
    ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤ 2*(b-a)*(P.spent D 0 b-P.spent D 0 a) := by
  have hi : Icc a b ⊆ Ico 0 T := fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  exact chord_estimate hab
    (fun u hu => (H.flow u (hi hu)).dx.continuousAt.continuousWithinAt)
    (fun u hu => (H.flow u (hi hu)).dy.continuousAt.continuousWithinAt)
    (fun _ h => (H.spent_deriv (hi h)).continuousAt.continuousWithinAt)
    (fun t h => (H.flow t (hi (Ioo_subset_Icc_self h))).dx)
    (fun t h => (H.flow t (hi (Ioo_subset_Icc_self h))).dy)
    (fun _ h => H.spent_deriv (hi (Ioo_subset_Icc_self h)))

lemma spent_lower (ht : t ∈ Ico 0 T) : P.radial 0 ≤ P.spent D 0 t := by
  have hz : P.radial 0 = P.spent D 0 0 := by simp [Path.spent]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,hz]
  have he := H.chord le_rfl ht.2 h
  apply hz.le.trans
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans he)
    (mul_pos (by norm_num) (sub_pos.mpr h)))

theorem spent_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : b < T) (hab : a < b)
    (hc : 0 < c) (hc' : ceiling (P.tensor 0) ≤ c) (hs : b ≤ S) :
    P.spent D 0 b-P.spent D 0 a ≤ allowance c (P.I 0) (P.radial 0) (P.h D 0) S := by
  have hp := ha.trans_lt hab
  have hj := (H.radial_bound hc hc' ⟨hp,hb⟩).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hc.le)) hc.le)
        (show 0 ≤ P.I 0 from add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have he := (mul_le_mul_of_nonneg_right (neg_le_abs (P.h D 0)) hp.le).trans
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  unfold allowance
  apply sub_le_sub _ (H.spent_lower ⟨ha,hab.trans hb⟩)
  unfold Path.spent
  linarith only [hj,he]

end RegularPart

end ThreeBody.Brake
