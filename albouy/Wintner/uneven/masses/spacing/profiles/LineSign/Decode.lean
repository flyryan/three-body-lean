module

public import LineSign.Cap

@[expose] public section
namespace LineSign
open Finset

def seed (d : ℕ) : ℤ := ((2^(d+1):ℕ):ℤ)
def valid (d h : ℕ) (z : ℤ) : Bool :=
  decide (0<z) && clear d h z.toNat

theorem Cap.certify {n b d h : ℕ} {p : ℝ → ℝ → ℝ} {z : ℤ}
    (s : Cap n b p) (r : n < 2^d) (m : valid d h z=true)
    (w : p (seed d) ((seed d:ℝ)^(b+1))=(z:ℝ))
    {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<p x y := by
  obtain ⟨ι,_,a,i,j,g,u,e⟩:=s
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at m
  let k (t : ι):=i t+(b+1)*j t
  have we : ∑ t,a t*seed d^(k t)=(z.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg m.1.le]
    have h₀ : ∑ t,(a t:ℝ)*(seed d:ℝ)^k t=(z:ℝ) := by
      rw [←w,e]
      exact sum_congr rfl (fun t _=>by rw [show k t = i t+(b+1)*j t from rfl,pow_add,pow_mul,mul_assoc])
    exact_mod_cast h₀
  have we' : ∑ t,|a t| < (2:ℤ)^d :=
    u.trans_lt (by exact_mod_cast r)
  have hn : z.toNat ≠ 0 := by omega
  let f (m : ℕ) := x^(m%(b+1))*y^(m/(b+1))
  have h₀ := positive (f:=f) m.2 we' we hn (by intro i;unfold f; positivity)
  have h₁ (t : ι) : f (k t)=x^(i t)*y^(j t) := by
    have hi : i t < b+1 := Nat.lt_succ_of_le (g t)
    unfold f k
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]
  simp_rw [h₁,←mul_assoc] at h₀
  rw [e]
  exact h₀

end LineSign
