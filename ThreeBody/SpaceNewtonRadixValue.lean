module

public import ThreeBody.SpaceNewtonRadixBound

/-! # Exact polynomial values, derivatives and integer encodings. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

def series (n : ℕ) (f : ℕ → ℕ) (t : ℝ) :=
  ∑ i ∈ range n, (f i : ℝ) * t^i

lemma series_zero (f : ℕ → ℕ) (n : ℕ) : series (n+1) f 0 = f 0 := by
  simp [series,sum_range_succ',pow_succ]

lemma series_one (f : ℕ → ℕ) (n : ℕ) : series n f 1 = ((∑ i ∈ range n, f i : ℕ) : ℝ) := by
  simp [series]

lemma series_bound (ht : |t| ≤ 1) (f : ℕ → ℕ) (n : ℕ) :
    |series n f t| ≤ ((∑ i ∈ range n, f i : ℕ) : ℝ) := by
  rw [series,Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)

lemma series_move (ht : |t| ≤ 1) (f : ℕ → ℕ) (n : ℕ) :
    |series (n+1) f t - f 0| ≤ ((∑ i ∈ range (n+1), f i : ℕ) : ℝ) - f 0 := by
  rw [series,sum_range_succ',sum_range_succ',pow_zero,mul_one,add_sub_cancel_right,
    Nat.cast_add,add_sub_cancel_right,Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)

lemma series_deriv (f : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    HasDerivAt (series n f) (series (n-1) (lower f) t) t := by
  have ht : ∀ i ∈ range n, HasDerivAt (fun x : ℝ => (f i:ℝ)*x^i)
      ((f i:ℝ)*(i*t^(i-1))) t := by
    intro i _
    simpa only [mul_one,Pi.pow_apply] using ((hasDerivAt_id' t).pow i).const_mul (f i:ℝ)
  have hd := HasDerivAt.fun_sum ht
  have he : ∑ i ∈ range n, (f i:ℝ)*(i*t^(i-1)) = series (n-1) (lower f) t := by
    cases n with
    | zero => simp [series]
    | succ n =>
      simp only [series,sum_range_succ',Nat.cast_zero,zero_mul,mul_zero,add_zero,
        Nat.add_sub_cancel,lower,Nat.cast_mul]
      apply sum_congr rfl
      intro j _
      ring
  rw [he] at hd
  exact hd

lemma series_rep (p n : ℕ) (f : ℕ → ℕ) (t : ℝ) :
    Rep p 1 0 t 0 (∑ i ∈ range n, f i) 0 n (encode p n f) (series n f t) := by
  induction n with
  | zero => simpa [encode,series] using
      (Rep.nil : Rep p 1 0 t 0 0 0 0 0 0)
  | succ n ih =>
    have hh := Rep.term (p:=p) (S:=1) (x:=0) (t:=t) (n:=0) n 0 (f n) (Nat.zero_le _)
    simpa only [encode,series,sum_range_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
      Nat.sub_zero,add_zero,mul_one,pow_zero,Int.natAbs_natCast,Int.cast_natCast,max_self,
      max_eq_right (Nat.le_succ n)] using ih.plus hh

end Radix

end Newton

end ThreeBody.Space
