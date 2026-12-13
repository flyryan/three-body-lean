module

public import ThreeBody.SpaceLocalPoly

/-! # Explicit cost of truncation and rounding in polynomial products -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

/-- Coefficient excess is paid for by its absolute sum. -/
lemma tail_bound (p : Coeff) (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |ev p x - ev (p.take n) x| ≤ cost (p.drop n) := by
  induction n generalizing p with
  | zero => simpa [ev] using ev_bound p hx
  | succ n ih =>
    cases p with
    | nil => simp [ev,cost]
    | cons a p =>
      simp only [List.take_succ_cons,List.drop_succ_cons,ev,add_sub_add_left_eq_sub,
        ←mul_sub,abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (ih p)

def down (k : ℕ) (p : Coeff) : Coeff := p.map (fun a : ℤ => a >>> k)
def unit (k : ℕ) : ℝ := (2:ℝ)^k

lemma unit_pos (k : ℕ) : 0 < unit k := by unfold unit; positivity

lemma floor_error (a : ℤ) (k : ℕ) :
    |(a:ℝ) - unit k * (↑(a >>> k):ℝ)| ≤ unit k := by
  have h : 0 < (2:ℤ)^k := by positivity
  have hm : (a:ℤ) >>> k = a / (2:ℤ)^k := by
    rw [Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ : (a / (2:ℤ)^k : ℤ) * (2:ℝ)^k ≤ (a:ℝ) := by
    exact_mod_cast Int.ediv_mul_le a h.ne'
  have h₂ : (a:ℝ) < (↑(a / (2:ℤ)^k) + 1) * (2:ℝ)^k := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a h
  rw [hm,unit,abs_le]
  constructor <;> linarith [show (0:ℝ) < 2^k by positivity]

lemma down_error (p : Coeff) (k : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |ev p x - unit k * ev (down k p) x| ≤ p.length * unit k := by
  induction p with
  | nil => simp [ev,down]
  | cons a p ih =>
    change |ev (a :: p) x - unit k * ev ((a >>> k)::down k p) x| ≤ _
    rw [ev,ev,show (a:ℝ) + x * ev p x - unit k *
       ((↑(a >>> k):ℝ) + x * ev (down k p) x) =
       ((a:ℝ) - unit k * (↑(a >>> k):ℝ)) + x * (ev p x - unit k * ev (down k p) x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hx.1,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ (unit k)]
    exact add_le_add (floor_error _ _) ((mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ih)

lemma cut_bound (p : Coeff) (k n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |ev p x - unit k * ev (down k (p.take n)) x| ≤
      (cost (p.drop n):ℝ) + n*unit k := by
  refine (abs_sub_le _ (ev (p.take n) x) _).trans
    (add_le_add (tail_bound _ _ hx) ((down_error _ _ hx).trans ?_))
  apply mul_le_mul_of_nonneg_right _ (unit_pos k).le
  rw [List.length_take]
  exact_mod_cast min_le_left n p.length

def up (k n : ℕ) := (n >>> k) + 1

lemma up_bound (k n : ℕ) : (n:ℝ) ≤ up k n * unit k := by
  have he : n < up k n * 2^k := by
    rw [up,Nat.shiftRight_eq_div_pow]
    have h₁ := Nat.mod_lt n (show 0 < 2^k by positivity)
    have h₂ := Nat.mod_add_div n (2^k)
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n / _)]
    omega
  unfold unit
  exact_mod_cast he.le

end Local

end ThreeBody.Space
