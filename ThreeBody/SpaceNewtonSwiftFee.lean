module

public import ThreeBody.SpaceNewtonPack

/-! # An integer majorant for coefficients divided by their degree. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
namespace Swift
variable {p q : Coeff} {a b c : ℤ} {i j : ℕ}

/-- Upper integer quotient with denominator at least one. -/
def up (k a : ℕ) := (a + (max 1 k - 1)) / max 1 k

lemma up_le {a b k : ℕ} : up k a ≤ b ↔ a ≤ b * max 1 k := by
  rw [up,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]
  omega

lemma low_up (k a : ℕ) : a ≤ up k a * max 1 k := up_le.mp le_rfl

@[simp] lemma up_zero (k : ℕ) : up k 0 = 0 := Nat.eq_zero_of_le_zero (up_le.mpr (by simp))

/-- A coefficient of degree j starting at offset k contributes
ceil(|c| / max(1,k+j)). -/
def fee : ℕ → Coeff → ℕ
  | _, [] => 0
  | k, c::p => up k c.natAbs + fee (k+1) p

lemma fee_head (k : ℕ) (p : Coeff) :
    fee k p = up k (p.headD 0).natAbs + fee (k+1) p.tail := by
  cases p <;> simp [fee]

lemma fee_shift (k : ℕ) (p : Coeff) : fee (k+1) p ≤ fee k p := by
  induction p generalizing k with
  | nil => simp [fee]
  | cons c p ih =>
    rw [fee,fee]
    exact add_le_add (up_le.mpr ((low_up k c.natAbs).trans
      (Nat.mul_le_mul_left _ (by omega)))) (ih _)

lemma fee_times (k : ℕ) (a : ℤ) (p : Coeff) :
    fee k (times a p) ≤ a.natAbs * fee k p := by
  induction p generalizing k with
  | nil => simp [fee,times]
  | cons c p ih =>
    change fee k ((a*c)::times a p) ≤ _
    rw [fee,fee,Int.natAbs_mul,mul_add]
    refine add_le_add (up_le.mpr ?_) (ih _)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (low_up _ _)

lemma fee_plus (k : ℕ) (p q : Coeff) : fee k (plus p q) ≤ fee k p + fee k q := by
  induction p generalizing k q with
  | nil => simp [fee,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [fee,plus]
    | cons b q =>
      rw [plus,fee,fee,fee,add_add_add_comm (up k a.natAbs)]
      refine add_le_add (up_le.mpr ?_) (ih _ _)
      rw [add_mul]
      exact (Int.natAbs_add_le _ _).trans (add_le_add (low_up _ _) (low_up _ _))

theorem fee_product (k : ℕ) (p q : Coeff) :
    fee k (convolution p q) ≤ cost p * fee k q := by
  induction p with
  | nil => simp [convolution,cost,fee]
  | cons a p ih =>
    rw [convolution,cost,add_mul]
    refine (fee_plus _ _ _).trans (add_le_add (fee_times _ _ _) ?_)
    rw [fee,Int.natAbs_zero,up_zero,zero_add]
    exact (fee_shift _ _).trans ih

end Swift

end Newton

end ThreeBody.Space
