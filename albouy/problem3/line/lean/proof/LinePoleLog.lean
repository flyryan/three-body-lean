import LinePoleLocal

/-! The coefficient of a logarithmic derivative is the multiplicity of its zero. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


def ratio (D : E → E) (x : E) := D x / x

lemma product (d : Law D) (a : x ≠ 0) (b : y ≠ 0) :
    ratio D (x*y) = ratio D x + ratio D y := by
  unfold ratio
  rw [prodD d]
  field_simp

lemma power (d : Law D) (h : u ≠ 0) (n : ℕ) :
    ratio D (u^n) = (n:E)*ratio D u := by
  unfold ratio
  have k := LogPole.powers d u n
  have j := pow_ne_zero n h
  field_simp
  linear_combination k

variable (a : Local S u) (d : Law D) (s : Stable S D)
include a d s

theorem Local.regular_log (k : x ∈ S) (h : x ≠ 0) :
    ∃ n : ℕ, ratio D x - (n:E)*ratio D u ∈ S := by
  obtain ⟨n,y,g,v,e⟩ := a.unit_part k h
  have l : y ≠ 0 := fun b => h (by rw [e,b,mul_zero])
  refine ⟨n,?_⟩
  rw [e,product d (pow_ne_zero _ a.ne) l,power d a.ne,add_sub_cancel_left,ratio,div_eq_mul_inv]
  exact S.mul_mem (s y g) v

theorem Local.log (x : E) : u * ratio D x ∈ S := by
  by_cases e : x = 0
  · simp [ratio,e]
  obtain ⟨n,g⟩ := a.clear x
  obtain ⟨k,b⟩ := a.regular_log d s g (mul_ne_zero (pow_ne_zero _ a.ne) e)
  rw [product d (pow_ne_zero _ a.ne) e,power d a.ne] at b
  have t : u * ratio D u ∈ S := by rw [ratio,mul_div_cancel₀ _ a.ne];exact s _ a.reg
  have y := S.add_mem (S.mul_mem a.reg b)
    (S.mul_mem (S.sub_mem (nat_mem S k) (nat_mem S n)) t)
  convert y using 1
  ring

end
end Three.LinePole
