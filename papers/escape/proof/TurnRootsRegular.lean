import TurnRootsHeight

/-! The first transport law bounds A on every branch with bounded inverse size. -/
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
lemma mild (n : w∈P.S) : Value P (U z w) 0 := by
  obtain ⟨u,t⟩:=v.data.full w n
  simpa [U] using (v.data.vanish.pow 3).mul t

omit [CharZero K] [CharZero E] in
theorem quiet_torque (n : w∈P.S) :
    Value P (TurnZero.torque z (U z w) (spin (P.i T) (P.i S) z)) (-8) := by
  have c : Value P 8 (8:K) := by simpa using P.nat 8
  simpa [TurnZero.torque] using ((v.data.vanish.pow 3).sub c).sub ((spin_at v).mul (mild v n))

theorem bound (n : w∈P.S) (l : 0≤q) (p : Value P (ratio (logD D z) w) (q:K)) :
    L z w b∈P.S := by
  by_contra a
  obtain ⟨m,j,c⟩:=v.data.pole a
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have f:= (P.one.add p).add ((two.mul (quiet_torque v n)).mul (inverse_at_pole a))
  have t : L z w b≠0 := mul_ne_zero (mul_ne_zero v.data.nz v.state.nb) v.state.nw
  have r : ratio (logD D z) (L z w b)=1+ratio (logD D z) w+
      2*TurnZero.torque z (U z w) (spin (P.i T) (P.i S) z)*(L z w b)⁻¹ := by
    rw [ratio,first v,div_eq_mul_inv,add_mul,mul_inv_cancel_right₀ t]
  rw [r] at c
  have x : m=1+q := by exact_mod_cast (show (m:K)=1+↑q by simpa using c.unique f)
  linarith

end
end Three.TurnRoots
