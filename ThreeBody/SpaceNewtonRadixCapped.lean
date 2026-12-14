module

public import ThreeBody.SpaceNewtonRadixValue

/-! # Uniform digit budgets for evaluation and verified differentiation. -/
@[expose] public section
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

def unsigned (p n w : ℕ) : Code := ⟨total p w,0,n,w⟩

def head (p w : ℕ) := w % ((1:ℕ) <<< p)
noncomputable def value (p n w : ℕ) := series n (digit p w)

structure Capped (p n a w : ℕ) : Prop where
  small : w < (2^p)^n
  digits : ∀ i < n, digit p w i ≤ a

lemma masked (hp : 0 < p) (ha : a < 2^p) (hm : (w &&& (a * ones p n)) = w) :
    Capped p n a w := by
  obtain ⟨h₁,h₂⟩ := masked_digits hp ha hm
  exact ⟨h₁,h₂⟩

variable (hc : Capped p n a w) (hp : 0 < p) (hn : n ≤ 2^l)
  (hs : n*a+1 < 2^p)

include hc hp hs in
lemma Capped.sum : total p w = ∑ i ∈ range n, digit p w i := by
  exact (congrArg (total p) (encode_digit hc.small).symm).trans
    (total_encode hp hc.digits hs)

include hc hp hs in
lemma Capped.says (t : ℝ) : Code.Says p 1 0 t (unsigned p n w) (value p n w t) := by
  have hr := series_rep p n (digit p w) t
  rw [encode_digit hc.small,← hc.sum hp hs] at hr
  exact hr

include hc hp hs in
lemma Capped.last : value p n w 1 = total p w := by
  rw [value,series_one,hc.sum hp hs]

include hc hp hs in
lemma Capped.bound (ht : |t| ≤ 1) : |value p n w t| ≤ total p w := by
  rw [hc.sum hp hs]
  exact series_bound ht _ _

lemma first (h : 0 < n) : value p n w 0 = head p w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [value,series_zero,digit_zero,head,Nat.shiftLeft_eq,one_mul]

include hc hp hs in
lemma Capped.move (h : 0 < n) (ht : |t| ≤ 1) :
    |value p n w t - head p w| ≤ (total p w:ℝ) - head p w := by
  rw [hc.sum hp hs,head,Nat.shiftLeft_eq,one_mul,←digit_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact series_move ht _ _

include hc hn in
lemma Capped.deriv_word :
    diff p l w = encode p (n-1) (lower (digit p w)) :=
  (congrArg (diff p l) (encode_digit hc.small).symm).trans
    (diff_ok (fun i _ => digit_lt p w i) hn)

include hc hn hs in
lemma Capped.next : Capped p (n-1) (n*a) (diff p l w) := by
  have ub := lower_bound hc.digits
  have hl : ∀ i < n-1, lower (digit p w) i < 2^p :=
    fun i hi => (ub i hi).trans_lt (by omega)
  rw [hc.deriv_word hn]
  refine ⟨encode_lt hl,fun i hi => ?_⟩
  rw [digit_encode hl hi]
  exact ub i hi

include hc hn hs in
lemma Capped.derivative (t : ℝ) :
    HasDerivAt (value p n w) (value p (n-1) (diff p l w) t) t := by
  have ub := lower_bound hc.digits
  have hl : ∀ i < n-1, lower (digit p w) i < 2^p :=
    fun i hi => (ub i hi).trans_lt (by omega)
  have he : value p (n-1) (diff p l w) t = series (n-1) (lower (digit p w)) t := by
    rw [hc.deriv_word hn]
    unfold value series
    apply sum_congr rfl
    intro i hi
    rw [digit_encode hl (mem_range.mp hi)]
  rw [he]
  exact series_deriv _ _ _

end Radix

end Newton

end ThreeBody.Space
