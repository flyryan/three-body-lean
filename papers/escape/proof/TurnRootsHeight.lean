import TurnRootsPole

/-! The strong energy bound follows only after determining the order. -/
namespace Three.TurnRoots
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero
variable (v : Near P D z w b e γ T S h)
include v


omit [CharZero E] in
lemma height_ne : height γ T S≠0 := by
  apply div_ne_zero _ (mul_ne_zero (by norm_num) v.gap)
  rcases v.axis with ⟨n,rfl⟩|⟨rfl,n⟩
  · simpa using mul_ne_zero v.ng n
  · simpa using n

omit [CharZero K] [CharZero E] in
lemma pole_energy :
    B z b * metric (P.i γ) z (ratio (logD D z) w) =
    2*P.i γ * (P.i h*z^6/(U z w)^2 + (z^3+P.i e*z^2)/(U z w))-cost (P.i γ) (P.i T) (P.i S) z := by
  rw [full_energy v,U]
  field_simp [v.data.nz,v.state.nw]

theorem pole_height (n : w∉P.S) : Value P (B z b) (height γ T S) := by
  have i:=pole_unit v n
  have l:=polar_ne v
  have m:=metric_at v (pole_order v n)
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have d:=v.data.vanish
  have c:=((two.mul (P.const γ)).mul
    ((((P.const h).mul (d.pow 6)).div (i.pow 2) (pow_ne_zero 2 l)).add
      (((d.pow 3).add ((P.const e).mul (d.pow 2))).div i l))).sub (cost_at v)
  have k:=m.reduce (mul_ne_zero (neg_ne_zero.mpr v.gap) (by norm_num))
      c (by rw [mul_comm,pole_energy v])
  simp only [zero_pow (by decide : 6≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
    mul_zero,zero_div,zero_add,zero_sub] at k
  convert k using 1
  rw [height,neg_mul,neg_div_neg_eq]
  ring

end
end Three.TurnRoots
