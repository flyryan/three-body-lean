import TurnLimitFlat

/-! A unit size has a fixed leading value and no linear term. -/
namespace Three.TurnLimit
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


open TurnFlat

theorem forcing (f : Flat P z b 0) :
    Flat P z (grav z/w) T := by
  have n : Flat P z 2 (2:K):= by simpa [map_ofNat] using Flat.const P z 2
  have k:= (spin_flat v).sub (((f.deriv v.data).sub (n.mul f)).div n v.data (by norm_num))
  rw [v.speed,drive] at k
  convert k using 1 <;> ring

theorem unit (u : Value P w a) (n : a≠0) :
    T≠0 ∧ Flat P z w (1/T) := by
  have j : Value P w⁻¹ (1/a) := by simpa using P.one.div u n
  have p:=unit_log v.data u n
  have t : T=1/a:=by
    have k:=sign v p j
    linear_combination k
  have nt : T≠0:=by rw [t];exact div_ne_zero one_ne_zero n
  have f:=forcing v (limit v j p (by norm_num))
  have g:=(grav_flat v).div f v.data nt
  rw [div_div_cancel₀ ((grav_at v).ne one_ne_zero)] at g
  exact ⟨nt,g⟩

theorem pole (p : Value P pt (q:K)) (u : w∉P.S) (nt : T≠0) :
    q= -1 ∧ Value P b (-T) := by
  have j:=inverse_at_pole u
  have k:=(mul_eq_zero.mp (sign v p j)).resolve_left (by simpa using nt)
  have l : q^2-1=0:=by exact_mod_cast k
  have n:=negative v.data p u
  have c : (q+1)*(q-1)=0:=by linear_combination l
  exact ⟨by rcases mul_eq_zero.mp c with h|h <;> linarith,by simpa using finite v j⟩

end
end Three.TurnLimit
