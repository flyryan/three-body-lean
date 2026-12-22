import LineMinimalMinimal

/-! Read the differentiated polynomial in descending powers, with zero extension at the last row -/
namespace Three.LineMinimal
noncomputable section
open ZPlane LinePole Polynomial
variable {E L : Type*} [Field E] [Field L] {D Z : E → E} {F : L → L} {j : E →+* L} {p q : E[X]} {s : L} {H : E} {i n : ℕ}


def entries (p : E[X]) (i : ℕ) := if i ≤ p.natDegree then p.coeff (p.natDegree-i) else 0

lemma end_value (p : E[X]) : entries p p.natDegree = p.coeff 0 := by
  rw [entries,ite_eq_left le_rfl,Nat.sub_self]

theorem rows (d : Law D) (g : Law Z) (y : p.Monic) (l : p.coeff 0 ≠ 0)
    (a : residual d g H p = 0) :
    Recurrence D Z H p.natDegree (entries p) := by
  refine ⟨?_,by rw [end_value];exact l,?_⟩
  · rw [entries,ite_eq_left (Nat.zero_le _),Nat.sub_zero];exact y
  intro i u
  rw [end_value]
  rcases u.eq_or_lt with e|e
  · subst i
    have q : entries p (p.natDegree+1) = 0 := by rw [entries,ite_eq_right (by omega)]
    rw [q,d.zero,end_value,Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero,
      show ratio Z (p.coeff 0)*p.coeff 0 = Z (p.coeff 0) from div_mul_cancel₀ _ l]
    ring
  have t : i+1 ≤ p.natDegree := e
  have w : p.natDegree-(i+1)+1 = p.natDegree-i := by omega
  have b := congrArg (fun f : E[X] => f.coeff (p.natDegree-(i+1)+1)) a
  change (residual d g H p).coeff (p.natDegree-(i+1)+1) = (0:E[X]).coeff _ at b
  rw [residual,coeff_add,coeff_X_mul,first,second,w,coeff_zero,Nat.cast_sub t,
    Nat.cast_succ] at b
  rw [entries,ite_eq_left t,entries,ite_eq_left u]
  linear_combination b

end
end Three.LineMinimal
