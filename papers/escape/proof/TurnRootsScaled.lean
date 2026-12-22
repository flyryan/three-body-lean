import TurnZeroFinal

/-! Control z times the scaled energy before determining the logarithmic order. -/
namespace Three.TurnRoots
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero
variable (v : Near P D z w b e γ T S h)
include v


omit [CharZero K] [CharZero E] in
theorem distinct : T-S ≠ 0 := by
  rcases v.axis with ⟨n,rfl⟩|⟨rfl,n⟩ <;> simpa using n

omit [CharZero K] [CharZero E] in
theorem metric_at {y : E} (t : Value P y a) :
    Value P (metric (P.i γ) z y) (-(γ-1)*a^2) := by
  have c:=v.data.vanish.pow 2
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have l:=(((((c.add ((P.const γ).sub P.one)).mul (TurnZero.gap v)).mul
    (t.pow 2)).sub (((two.mul c).mul (TurnZero.gap v)).mul t))).add (v.data.vanish.pow 4)
  simpa [metric] using l

theorem vanishes (n : w∉P.S) : Value P (z*B z b) 0 := by
  obtain ⟨q,neg,u⟩:=v.data.pole n
  have qn : (q:K)≠0 := by exact_mod_cast neg.ne
  have i:=inverse_at_pole n
  have z₀:=v.data.vanish
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have c:= ((two.mul (P.const γ)).mul
    (((z₀.mul (P.const h)).mul (i.pow 2)).add ((z₀.add (P.const e)).mul i))).sub
      (z₀.mul (cost_at v))
  have k:=(metric_at v u).reduce (mul_ne_zero (neg_ne_zero.mpr v.gap) (pow_ne_zero 2 qn))
    c (by rw [mul_comm,scaled_energy v])
  simpa using k

end
end Three.TurnRoots
