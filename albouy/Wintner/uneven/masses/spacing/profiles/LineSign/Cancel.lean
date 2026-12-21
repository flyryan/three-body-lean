module

public import LineSign.Surface

@[expose] public section
namespace LineSign

open Finset

theorem Cap.cancel {n b d : ℕ} {p : ℝ → ℝ → ℝ}
    (s : Cap n b p) (r : n < 2^d)
    (w : p (seed d) ((seed d:ℝ)^(b+1))=0)
    (x y : ℝ) : p x y=0 := by
  obtain ⟨ι,_,a,i,j,g,u,e⟩:=s
  let k (t : ι):=i t+(b+1)*j t
  have we : ∑ t,a t*seed d^(k t)=0 := by
    have h₀ : ∑ t,(a t:ℝ)*(seed d:ℝ)^k t=0 := by
      rw [←w,e]
      exact sum_congr rfl (fun t _=>by rw [show k t = i t+(b+1)*j t from rfl,pow_add,pow_mul,mul_assoc])
    exact_mod_cast h₀
  have we' : ∑ t,|a t| < seed d := by
    have h : n < 2^(d+1) := r.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    exact u.trans_lt (by unfold seed;exact_mod_cast h)
  let f (m : ℕ) := x^(m%(b+1))*y^(m/(b+1))
  have h₀ := EqualStep.Pack.transfer _ _ _ we' we f
  have h₁ (t : ι) : f (k t)=x^(i t)*y^(j t) := by
    have hi : i t < b+1 := Nat.lt_succ_of_le (g t)
    unfold f k
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]
  simp_rw [h₁,←mul_assoc] at h₀
  rw [e]
  exact h₀

theorem Form.simple (f : Form) : Fit f.mass f.deg f := by
  induction f with
  | left => simpa only [Fit,mass,deg,left_val] using Cap.left
  | right =>
    simpa only [Fit,mass,deg,right_val] using
      Cap.right.lift (le_refl _) (show 0≤1 by decide)
  | atom z => simpa only [Fit,mass,deg,atom_val] using Cap.atom z
  | neg f ih => simp only [Fit,mass,deg,val];exact Cap.neg ih
  | add f g hi hj => exact hi.add hj
  | mul f g hi hj => exact hi.mul hj
  | pow f k hi => exact hi.pow k

end LineSign
