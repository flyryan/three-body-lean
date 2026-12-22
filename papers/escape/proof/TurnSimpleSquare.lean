import TurnProductFinal

/-! A vanishing square has a vanishing root, even in an unordered residue field. -/
namespace Three.TurnSimple
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "zM" => mass z (P.i γ) (ratio H w)
include v


omit v [CharZero K] [CharZero E] in
theorem square (u : Data P H z) (h : Value P (x^2) 0) : Value P x 0 := by
  by_cases p : x∈P.S
  · obtain ⟨a,l⟩:=u.full _ p
    have k : a=0:=sq_eq_zero_iff.mp ((l.pow 2).unique h)
    exact k ▸ l
  have n : x≠0:=fun t=>p (t.symm ▸ P.S.zero_mem)
  have e:=h.mul ((inverse_at_pole p).pow 2)
  rw [← mul_pow,mul_inv_cancel₀ n,one_pow,zero_mul] at e
  exact (one_ne_zero (P.one.unique e)).elim

omit [CharZero K] [CharZero E] in
theorem first (p : Value P pt (-1)) (f : Value P (zM/z^2) γ) :
    Value P ((pt+1)/z) 0 := by
  have k:=f.sub ((((P.const γ).mul (band_at v)).mul (p.pow 2)))
  have l : Value P (((band z*pt+1)/z)^2) 0 := by
    convert k using 1
    · rw [mass,div_pow];field_simp [v.data.nz];ring
    · ring
  convert (square v.data l).add (v.data.vanish.mul p) using 1
  · rw [band];field_simp [v.data.nz];ring
  · ring

end
end Three.TurnSimple
