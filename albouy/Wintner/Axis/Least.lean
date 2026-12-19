module

public import Axis.Pole

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {s₀ : Finset ι} {X d w : ι → E} {P : E} {i j : ι}
open Finset

namespace Pole
variable (u : Pole v B s₀ X d w P)
include u

theorem large (a : i∈s₀) (b : v (d i)<1) : 1<v (lineWeight w d X i) := by
  rw [u.measure a,u.unit a b,lt_div_iff₀ (pow_pos (v.pos_iff.mpr (u.apart i a)) _),one_mul]
  have e := weaker b.le (by decide : 1≤3)
  rw [pow_one] at e
  exact e.trans_lt b

theorem smaller (a : i∈s₀) (b : v (d i)<1)
    (c : j∈s₀) (g : v (d i)<v (d j)) :
    v (lineWeight w d X j) < v (lineWeight w d X i) := by
  have p := v.pos_iff.mpr (u.apart i a)
  have r := v.pos_iff.mpr (u.apart j c)
  by_cases l : v (d j)<1
  · rw [u.measure a,u.measure c,u.unit a b,u.unit c l,one_div,one_div]
    exact (inv_lt_inv₀ (pow_pos r _) (pow_pos p _)).mpr
      (pow_lt_pow_left₀ g zero_le (by decide))
  have e := le_of_not_gt l
  apply lt_of_le_of_lt _ (u.large a b)
  rw [u.measure c,div_le_iff₀ (pow_pos r _),one_mul]
  have k := u.xBound c
  rw [max_eq_right e] at k
  exact k.trans (by simpa only [pow_one] using pow_le_pow_right₀ e (by decide : 1≤3))

theorem tied :
    ∃ i∈s₀, ∃ j∈s₀, i≠j ∧ v (d i)<1 ∧ v (d i)=v (d j) ∧
    ∀ k∈s₀, v (d i)≤v (d k) := by
  classical
  obtain ⟨k,hk,g⟩ := u.small
  obtain ⟨i,hi,f⟩ := exists_min_image s₀ (fun n => v (d n)) ⟨k,hk⟩
  have b := (f k hk).trans_lt g
  refine ⟨i,hi,?_⟩
  by_contra bad
  have l : v (∑ j∈s₀.erase i, lineWeight w d X j)<v (lineWeight w d X i) := by
    apply v.map_sum_lt ((u.large hi b).trans' zero_lt_one).ne'
    intro j hj
    obtain ⟨a,c⟩ := mem_erase.mp hj
    exact u.smaller hi b c ((f j c).lt_of_ne (fun e => bad ⟨j,c,a.symm,b,e,f⟩))
  have e := u.force
  rw [←add_sum_erase _ _ hi] at e
  exact l.ne (balance e).symm
end Pole
end Axis
