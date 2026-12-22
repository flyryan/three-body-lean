import TurnJetFinal

/-! Agreement with a constant modulo the square of the parameter. -/
namespace Three.TurnFlat
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}
open TurnDiff TurnJet


structure Flat (P : LineValue.Point K E) (z x : E) (a : K) : Prop where
  cmp : Agree P (z^2) x (P.i a)

namespace Flat

omit [CharZero K] [CharZero E] in
lemma const (P : LineValue.Point K E) (z : E) (a : K) :
    Flat P z (P.i a) a := ⟨Agree.const _ _ _⟩

omit [CharZero K] [CharZero E] in
lemma of_jet (u : Data P H z) (r : TurnJet.Jet P z x a i j) : Flat P z x a :=
  ⟨(r.base u).reg,P.constant a,(r.low u).reg⟩

omit [CharZero K] [CharZero E] in
lemma small (u : Data P H z) (h : x∈P.S) : Flat P z (z^2*x) 0 := by
  constructor
  refine ⟨P.S.mul_mem (u.vanish.pow 2).reg h,P.constant _,?_⟩
  rwa [map_zero,sub_zero,mul_div_cancel_left₀ _ (pow_ne_zero 2 u.nz)]

omit [CharZero K] [CharZero E] in
lemma first (h : Flat P z x a) (u : Data P H z) :
    Value P ((x-P.i a)/z) 0 := by
  have t:=small_product u.vanish h.cmp.diff
  rwa [show z*((x-P.i a)/z^2)=(x-P.i a)/z by field_simp [u.nz]] at t

omit [CharZero K] [CharZero E] in
lemma value (h : Flat P z x a) (u : Data P H z) : Value P x a := by
  have t:=small_product (h.first u) u.vanish.reg
  rw [div_mul_cancel₀ _ u.nz] at t
  simpa only [zero_add,sub_add_cancel] using t.add (P.const a)

end Flat

end
end Three.TurnFlat
