module

public import ThreeBody.SpaceFlyoutWaveCondense

/-! # Integer operations for the launch enclosure -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
def unit (n : ℕ) : Ball := ⟨den n,0⟩
def zero : Ball := ⟨0,0⟩
def reverse (a : Ball) : Ball := ⟨-a.mid,a.rad⟩
def both (l h : ℤ) : Ball := ⟨(l+h)/2,h-(l+h)/2⟩
def sqrtBall (n : ℕ) (a : Ball) :=
  both (scaledRoot n (lower a)) (scaledRoot n (upper a)+1)
def invert (n : ℕ) (a : Ball) :=
  both (quotient n n (upper a)) (quotient n n (max 1 (lower a))+1)
def readQ (n : ℕ) (z : ℤ) : ℚ := z / (den n:ℚ)

lemma readQ_eq (n : ℕ) (z : ℤ) : (readQ n z:ℝ) = Enclosures.read n z := by
  rw [readQ,Enclosures.read,Enclosures.gap,den]
  push_cast
  rw [one_div,inv_pow,div_eq_mul_inv]

lemma unit_ok (n : ℕ) : Holds n (unit n) 1 := by
  simp only [Holds,unit,read_den,sub_self,abs_zero]
  simp [Enclosures.read]

lemma zero_ok (n : ℕ) : Holds n zero 0 := by simp [Holds,zero,Enclosures.read]

lemma product_ok (hx : Holds n a x) (hy : Holds n b y) :
    Holds n (times n a b) (x*y) := (hx.product hy).shorten

lemma reverse_ok (hx : Holds n a x) : Holds n (reverse a) (-x) := by
  rw [Holds,reverse]
  simp only [Enclosures.read,Int.cast_neg,neg_mul,neg_sub_neg]
  rw [abs_sub_comm]
  exact hx

lemma both_ok {l h : ℤ} (hl : Enclosures.read n l ≤ x) (hh : x ≤ Enclosures.read n h) :
    Holds n (both l h) x := by
  have he := (read_mono n (show ((l+h)/2 - (h-(l+h)/2)) ≤ l by omega)).trans hl
  rw [read_sub] at he
  rw [Holds,both,abs_le]
  simp only [read_sub] at he ⊢
  constructor <;> linarith only [he,hh]

lemma sqrt_ok (hx : Holds n a x) : Holds n (sqrtBall n a) (√x) := by
  apply both_ok
  · exact (scaledRoot_spec n _).1.trans (Real.sqrt_le_sqrt hx.left)
  rw [read_add,read_one]
  exact (Real.sqrt_le_sqrt hx.right).trans (scaledRoot_spec n _).2.le

lemma invert_ok (hx : Holds n a x) (hd : Enclosures.gap n ≤ x) :
    Holds n (invert n a) (x⁻¹) := by
  have hx' := (gap_pos n).trans_le hd
  have hl : Enclosures.read n (max 1 (lower a)) ≤ x := by
    rcases le_total 1 (lower a) with hm|hm
    · rw [max_eq_right hm];exact hx.left
    rw [max_eq_left hm,read_one];exact hd
  have hc := (read_pos_iff n _).mp (hx'.trans_le hx.right)
  have hu : 0 < max 1 (lower a) := by omega
  apply both_ok
  · exact (quotient_bounds n n hc).1.trans (inv_anti₀ hx' hx.right)
  rw [read_add,read_one]
  exact (inv_anti₀ ((read_pos_iff n _).mpr hu) hl).trans (quotient_bounds n n hu).2.le

lemma half (hn : 0 < n) : Enclosures.gap n ≤ 1/2 := by
  rw [Enclosures.gap]
  simpa using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) hn

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
