module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A height bound for integral resultants -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Polynomial
variable {f g : ℤ[X]} {m n a b j : ℕ}

/-- Coefficient bound used for the determinant estimate. -/
def Bound (f : ℤ[X]) (a : ℕ) : Prop := ∀ i, (f.coeff i).natAbs ≤ a

lemma one_term (hf : Bound f a) (hg : Bound g b) (σ : Equiv.Perm (Fin (m+n))) :
    (∏ i, sylvester f g m n (σ i) i).natAbs ≤ b^m * a^n := by
  rw [Int.natAbs_prod,Fin.prod_univ_add]
  apply Nat.mul_le_mul
  · rw [show b^m=∏ _ : Fin m, b by simp]
    apply Finset.prod_le_prod
    intro i _
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · exact hg _
    exact Nat.zero_le _
  rw [show a^n=∏ _ : Fin n, a by simp]
  apply Finset.prod_le_prod
  intro i _
  simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
  split
  · exact hf _
  exact Nat.zero_le _

theorem estimate (hf : Bound f a) (hg : Bound g b) (m n : ℕ) :
    (resultant f g m n).natAbs ≤ (m+n).factorial * (b^m * a^n) := by
  rw [resultant,Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin (m+n)), b^m * a^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      exact one_term hf hg σ
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      smul_eq_mul]

theorem weight (hf : Bound f (2^a)) (hg : Bound g (2^b)) (hm : f.natDegree ≤ m)
    (hn : g.natDegree ≤ n) (hj : m+n ≤ 2^j) :
    (resultant f g).natAbs ≤ 2^(j*(m+n) + b*m + a*n) := by
  apply (estimate hf hg _ _).trans
  rw [add_assoc (j*_),(pow_add _ _ _),(pow_add _ (b*_) _),pow_mul,pow_mul,pow_mul]
  have h := Nat.add_le_add hm hn
  refine Nat.mul_le_mul ((Nat.factorial_le_pow _).trans ?_) ?_
  · exact (Nat.pow_le_pow_left (h.trans hj) _).trans (Nat.pow_le_pow_right (by positivity) h)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hm)
    (Nat.pow_le_pow_right (by positivity) hn)

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
