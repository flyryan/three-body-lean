import TurnMildIntegrate

/-! A possible first-order term in the scaled area variable remains free. -/
namespace Three.TurnMild
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero TurnRoots TurnLeading
variable {W : E} {i j l o : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "Atz" => L z w b
local notation "tz" => spin (P.i T) (P.i S) z
variable (v : Near P D z w b e γ T S h)
  (g : Value P w a) (p : Value P (ratio (logD D z) w) 0) (k : Value P (L z w b) 16)
include v g p k


theorem linear : ∃ i, Value P ((Atz-16)/z) i := by
  have n : Value P 16 (16:K):=by simpa using P.nat 16
  have d:=k.sub n
  rw [sub_self] at d
  have s:=v.data.vanish
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have t:= ((k.mul (quadratic v g p k).val).mul s).add
    ((two.mul (s.pow 2)).mul (P.one.sub ((spin_at v).mul g)))
  have hx : Hz (Atz-16)=(Atz-16)+
      (Atz*(pt/z^2)*z+2*z^2*(1-tz*w))*z := by
    have m : Hz 16=0 := by simpa only [map_ofNat] using v.data.fixed 16
    rw [v.data.law.sub,m,TurnZero.first v,TurnZero.torque,U]
    field_simp [v.data.nz]
    ring
  have f:=one_bound (n:=1) v.data d (by
    intro W q _ hi _ j c
    rw [pow_one] at j
    have t₁ := scalar c j P.one P.one t (by rw [one_mul,one_mul,hx])
    have w₁ : (q:K)=1 := by simpa using t₁
    have f₁ : q=1 := by exact_mod_cast w₁
    norm_num [f₁] at hi)
  rw [pow_one] at f
  exact v.data.full _ f

end
end Three.TurnMild
