import LineMinimalResidual

/-! The residual has no constant or surplus top coefficient -/
namespace Three.LineMinimal
noncomputable section
open ZPlane LinePole Polynomial
variable {E L : Type*} [Field E] [Field L] {D Z : E → E} {F : L → L} {j : E →+* L} {p q : E[X]} {s : L} {H : E} {i n : ℕ}


variable (d : Law D) (g : Law Z)

lemma constant (H : E) (y : p.coeff 0 ≠ 0) : (residual d g H p).coeff 0 = 0 := by
  rw [residual,coeff_add,coeff_X_mul_zero,zero_add,second,Nat.cast_zero,zero_mul,mul_zero,
    add_zero,ratio,div_mul_cancel₀ _ y,sub_self]

lemma degree (H : E) (w : p.Monic) : (residual d g H p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|n) v
  · omega
  rw [residual,coeff_add,coeff_X_mul,first,second,coeff_eq_zero_of_natDegree_lt v,g.zero]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ v) with h|h
  · rw [←h,show p.coeff p.natDegree = 1 from w,d.one]
    ring
  rw [coeff_eq_zero_of_natDegree_lt h,d.zero]
  ring

theorem exactness (v : Transport j D Z F s H) (e : s ≠ 0) (l : Least j s p) :
    residual d g H p = 0 :=
  l.remove e (root d g v l.root) (constant d g H (l.last e)) (degree d g H l.monic)

end
end Three.LineMinimal
