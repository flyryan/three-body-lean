import TurnSidesFinal

/-! The three scaled quantities at shape zero. -/
namespace Three.TurnZero
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway


def L (z w b : E) := z*b*w
def U (z w : E) := z^3*w
def B (z b : E) := b/z^4
def torque (z u t : E) := z^3-8-t*u
def kinetic (z p d : E) := N z*(d+p^2-p)+p

structure Near (P : LineValue.Point K E) (D : E → E) (z w b : E) (e γ T S h : K) : Prop where
  data : Data P (logD D z) z
  state : TurnShape.System D z w b (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h)
  axis : Axis T S
  gap : γ-1≠0
  ng : γ≠0

variable (v : Near P D z w b e γ T S h)
include v

omit [CharZero K] [CharZero E] in
theorem gap : Value P (N z) (-1) := by
  simpa [N] using (v.data.vanish.pow 2).sub P.one

omit [CharZero K] [CharZero E] in
theorem spin_at : Value P (spin (P.i T) (P.i S) z) (T-S) := by
  have k:=(P.const T).sub ((P.const S).div ((gap v).pow 2) (pow_ne_zero 2 (neg_ne_zero.mpr one_ne_zero)))
  simpa only [spin,neg_sq,one_pow,div_one] using k

omit [CharZero K] [CharZero E] in
theorem cost_at : Value P (cost (P.i γ) (P.i T) (P.i S) z) (γ*T-S) := by
  simpa only [cost,div_neg,div_one,sub_eq_add_neg] using ((P.const γ).mul (P.const T)).add ((P.const S).div (gap v) (neg_ne_zero.mpr one_ne_zero))

omit [CharZero K] [CharZero E] in
theorem rate_at :
    z*w*logD D z b=2*torque z (U z w) (spin (P.i T) (P.i S) z) := by
  rw [logD,v.state.speed,torque,pull,U]
  field_simp [v.data.nz,v.state.nw]

end
end Three.TurnZero
