import LineTameOrder

/-! A pole has strictly negative logarithmic residue, so its H derivative is also a pole. -/
namespace Three.LineTame
noncomputable section
open ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {z x y : E} {H D : E → E} {q : ℚ}


omit [CharZero K] [CharZero E] in
theorem inverse_at_pole (k : x∉P.S) : Value P x⁻¹ 0 := by
  have n : x≠0 := fun a => k (by rw [a];exact P.S.zero_mem)
  obtain ⟨m,t⟩ := P.loc.clear x
  induction m with
  | zero =>
    rw [pow_zero,one_mul] at t
    exact (k t).elim
  | succ m ih =>
    rcases P.loc.decide t with j|⟨b,v,r⟩
    · have g := P.S.mul_mem (P.S.pow_mem P.loc.reg m) j
      apply Value.small.mpr
      refine ⟨_,g,?_⟩
      rw [←mul_assoc,←pow_succ',mul_inv,mul_inv_cancel_left₀ (pow_ne_zero _ P.loc.ne)]
    rw [pow_succ',mul_assoc] at r
    exact ih (by rwa [mul_left_cancel₀ P.loc.ne r])

omit [CharZero K] [CharZero E] in
theorem ratio_inv (d : Law H) (e : x≠0) : ratio H x⁻¹ = -ratio H x := by
  unfold ratio
  rw [LineResidue.inv d e]
  field_simp

theorem Data.pole (u : Data P H z) (h : x∉P.S) :
    ∃ q : ℚ, q<0 ∧ Value P (ratio H x) (q:K) := by
  have s := inverse_at_pole h
  have e : x≠0 := fun i => h (by rw [i];exact P.S.zero_mem)
  obtain ⟨r,j,y,k⟩ := u.finite s.reg (inv_ne_zero e)
  have f : 0<r := lt_of_le_of_ne j (fun b => inverse_unit s (inv_ne_zero e) (k b.symm))
  rw [ratio_inv u.law e] at y
  exact ⟨-r,neg_neg_of_pos f,by simpa only [neg_neg,Rat.cast_neg] using y.neg⟩

theorem Data.value (u : Data P H z) (n : x ≠ 0) :
    ∃ q : ℚ, Value P (ratio H x) (q:K) := by
  by_cases h : x ∈ P.S
  · obtain ⟨q,_,s,_⟩ := u.finite h n
    exact ⟨q,s⟩
  obtain ⟨q,_,s⟩ := u.pole h
  exact ⟨q,s⟩

theorem Data.detect (u : Data P H z) (k : H x ∈ P.S) : x∈P.S := by
  by_contra v
  obtain ⟨q,w,g⟩ := u.pole v
  have l : Value P (ratio H x) 0 := by
    rw [ratio,div_eq_mul_inv,mul_comm]
    exact small_product (inverse_at_pole v) k
  exact (Rat.cast_ne_zero.mpr w.ne) (g.unique l)

end
end Three.LineTame
