import LinePolynomialFinite

/-! A polynomial that is regular above infinity is constant. -/
namespace Three.LinePolynomial
noncomputable section
open Polynomial LineValue LineChart LineBranch
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {s x : E}
  {i : K →+* E} {j : FieldOf K →+* E} {p : K[X]}


theorem Param.peel (m : Param i s j) (n : s≠0) (p : K[X]) :
    polyMap j p.divX = s⁻¹*(polyMap j p-i (p.coeff 0)) := by
  conv_rhs => rw [m.step p,add_sub_cancel_right,mul_comm _ s,inv_mul_cancel_left₀ n]

theorem Param.constant (m : Param P.i s j) (n : s≠0) (v : Value P s⁻¹ 0)
    (b : polyMap j p ∈ P.S) : ∃ c : K, polyMap j p=P.i c := by
  suffices t : ∀ k : ℕ, ∀ q : K[X], q.natDegree≤k →
      polyMap j q ∈ P.S → ∃ c : K, polyMap j q=P.i c by exact t _ p le_rfl b
  intro k
  induction k with
  | zero =>
    intro q e _
    exact ⟨q.coeff 0, (congrArg (polyMap j)
      (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero e))).trans (m.const _)⟩
  | succ k ih =>
    intro q e f
    have y : Value P (polyMap j q.divX) 0 := by
      rw [m.peel n q]
      exact LineTame.small_product v (P.S.sub_mem f (P.constant _))
    have g : q.divX.natDegree≤k := by rw [natDegree_divX_eq_natDegree_tsub_one];omega
    obtain ⟨c,h⟩ := ih _ g y.reg
    rw [h] at y
    have i := (P.const c).unique y
    exact ⟨q.coeff 0,by rw [m.step q,h,i,map_zero,zero_mul,zero_add]⟩

theorem Param.linear (m : Param P.i s j) (n : s≠0) (v : Value P s⁻¹ 0)
    (b : s⁻¹*polyMap j p ∈ P.S) :
    ∃ c d : K, polyMap j p=P.i c*s+P.i d := by
  have k : polyMap j p.divX ∈ P.S := by
    rw [m.peel n p,mul_sub]
    exact P.S.sub_mem b (P.S.mul_mem v.reg (P.constant _))
  obtain ⟨c,h⟩ := m.constant n v k
  exact ⟨c,p.coeff 0,by rw [m.step p,h]⟩

end
end Three.LinePolynomial
