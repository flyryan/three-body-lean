import TurnSplitFinal

/-! Vieta identities after multiplying both roots by the angular gap. -/
namespace Three.TurnTest
noncomputable section
open TurnField TurnRead TurnThree TurnEnergy IsoGlobal TurnSplit TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h g b r s : FieldOf K} {q A H U L x : E} {k β : FieldOf K} {N : ℕ} {c : ℕ → E} {F : Point (FieldOf K) E → Prop}


variable (t : Board φ ψ D Z δ d) (e : ψ (C h)=φ (C k)) (l : h≠0)
include t e l

omit [CharZero K] [CharZero E] in
theorem positive : k≠0 := by
  intro u
  have b:=(map_ne_zero_iff _ t.other.inj).mpr (C_ne_zero.mpr l)
  exact b (by rw [e,u,map_zero,map_zero])

omit [CharZero K] [CharZero E] in
theorem sum (m : h*(s+r)= -g) :
    q*ψ (C s)+q*ψ (C r)=φ (C (-k⁻¹))*(q*ψ (C g)) := by
  apply mul_left_cancel₀ ((map_ne_zero_iff _ t.other.inj).mpr (C_ne_zero.mpr l))
  rw [←mul_add,←map_add,←map_add,mul_left_comm,←map_mul,←map_mul,m,map_neg,map_neg,
    e,←mul_assoc,←map_mul,←map_mul,mul_neg k k⁻¹,mul_inv_cancel₀ (positive t e l),
    map_neg,map_one,map_neg,map_one]
  ring

omit [CharZero K] [CharZero E] in
theorem prod (v : q^2*ψ (C b)=φ (C β)) (m : h*(s*r)=b) :
    q*ψ (C s)*(q*ψ (C r))=φ (C (β/k)) := by
  apply mul_left_cancel₀ ((map_ne_zero_iff _ t.other.inj).mpr (C_ne_zero.mpr l))
  rw [show q*ψ (C s)*(q*ψ (C r))=q^2*(ψ (C s)*ψ (C r)) by ring,←map_mul,←map_mul,
    mul_left_comm,←map_mul,←map_mul,m,v,e,←map_mul,←map_mul,
    mul_div_cancel₀ _ (positive t e l)]

end
end Three.TurnTest
