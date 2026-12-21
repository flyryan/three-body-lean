module

public import LineSign.Mask

@[expose] public section
noncomputable section
namespace LineSign
open EqualStep.Pack Finset
variable {d h n : ℕ} {ι : Type} [Fintype ι] {a : ι→ℤ} {k : ι→ℕ}

/-- If every top bit is clear, even negative input terms can only sum
to nonnegative coefficients. The weight is checked before decoding. -/
lemma recover (m : clear d h n=true) (w : ∑ i,|a i| < 2^d)
    (e : ∑ i,a i*((2^(d+1) : ℕ):ℤ)^(k i)=(n:ℤ)) (j : ℕ) :
    bucket a k j = ((n/(2^(d+1))^j % 2^(d+1) : ℕ):ℤ) := by
  let B:ℕ:=2^(d+1)
  have b : (B:ℤ)=2^d+2^d := by unfold B;push_cast;rw [pow_succ];ring
  have p : (B:ℤ)≠0 := by unfold B; positivity
  have next_step (i : ℕ)
      (r : carry B a k i=((n/B^i : ℕ):ℤ)) :
      bucket a k i=((n/B^i%B:ℕ):ℤ) ∧ carry B a k (i+1)=((n/B^(i+1):ℕ):ℤ) := by
    rw [EqualStep.Pack.split] at r
    have e₁ : ((n/B^i%B : ℕ):ℤ)+((n/B^(i+1):ℕ):ℤ)*B=((n/B^i:ℕ):ℤ) := by
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      exact_mod_cast Nat.mod_add_div' (n/B^i) B
    have b₁ : |bucket a k i| < 2^d:=(budget a k i).trans_lt w
    have b₂ : ((n/B^i%B:ℕ):ℤ) < 2^d:=by exact_mod_cast digit_bound m i
    let t:=bucket a k i-((n/B^i%B:ℕ):ℤ)
    have b₃ : |t| < (B:ℤ):=by
      rw [b]
      unfold t
      rw [abs_lt] at b₁ ⊢
      omega
    have db : (B:ℤ) ∣ t:=by
      refine ⟨((n/B^(i+1):ℕ):ℤ)-carry B a k (i+1),?_⟩
      unfold t
      linear_combination r-e₁
    have z:=sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd db b₃)
    refine ⟨z,mul_right_cancel₀ p ?_⟩
    linear_combination r-e₁-z
  have c (i : ℕ) : carry B a k i=((n/B^i:ℕ):ℤ):=by
    induction i with
    | zero => simpa [B,carry] using e
    | succ i ih => exact (next_step i ih).2
  exact (next_step j (c j)).1

end LineSign
