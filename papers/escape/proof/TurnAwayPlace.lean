import TurnOrderFinal

/-! Finite places other than zero, allowing either axis to turn. -/
namespace Three.TurnAway
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}


def Axis (T S : K) : Prop := (T≠0 ∧ S=0) ∨ (T=0 ∧ S≠0)

structure Here (P : LineValue.Point K E) (D : E → E) (z R w b : E) (e γ T S h r : K) : Prop where
  data : Data P (logD D z) z
  state : TurnShape.System D R w b (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h)
  atR : z=R-P.i r
  nr : r≠0
  axis : Axis T S

omit [CharZero K] [CharZero E] in
lemma spin_ne (g : Axis T S) (a : N r≠0) : spin T S r≠0 := by
  rcases g with ⟨n,rfl⟩|⟨rfl,n⟩
  · rwa [spin,zero_div,sub_zero]
  rw [spin,zero_sub]
  exact neg_ne_zero.mpr (div_ne_zero n (pow_ne_zero 2 a))

omit [CharZero K] [CharZero E] in
lemma pull_ne (t : r≠0) (a : r^3≠8) : pull r≠0 := by
  rw [pull,sub_ne_zero]
  exact fun h=>a (by simpa using (div_eq_iff (pow_ne_zero 3 t)).mp h.symm |>.symm)

variable (v : Here P D z R w b e γ T S h r)
include v

omit [CharZero K] [CharZero E] in
theorem value : Value P R r := by
  have a:=v.data.vanish.add (P.const r)
  rw [v.atR,sub_add_cancel,zero_add] at a
  exact a

omit [CharZero K] [CharZero E] in
theorem gap : Value P (N R) (N r) := ((value v).pow 2).sub P.one

omit [CharZero K] [CharZero E] in
theorem rot (u : N r≠0) :
    Value P (spin (P.i T) (P.i S) R) (spin T S r) :=
  (P.const T).sub ((P.const S).div ((gap v).pow 2) (pow_ne_zero _ u))

omit [CharZero K] [CharZero E] in
theorem gravity : Value P (pull R) (pull r) := by
  have n : Value P 8 (8:K):=by simpa using P.nat 8
  exact P.one.sub (n.div ((value v).pow 3) (pow_ne_zero _ v.nr))

end
end Three.TurnAway
