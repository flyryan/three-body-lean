import TurnMildLinear

/-! Kill a possible half-order correction by an Euler operator, without assuming it absent. -/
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


theorem residual :
    Value P ((2*Hz pt-5*pt+P.i e/8*z^2)/z^3) 0 := by
  obtain ⟨i,l⟩:=linear v g p k
  have n:=TurnZero.gap v
  have s:=v.data.vanish
  have t:=quadratic v g p k
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have eight : Value P 8 (8:K):=by simpa using P.nat 8
  have f:=((((l.mul ((two.mul t.val).sub t.dot)).sub
     ((k.mul s).mul (t.val.pow 2))).add
     ((s.mul k).mul ((t.dot.add (t.val.mul p)).sub t.val))).sub
     ((eight.mul s).mul t.val)).add
     ((n.mul p).mul (P.one.sub ((spin_at v).mul g)))
  have r:= (f.sub ((s.pow 2).mul (P.one.sub ((P.const T).mul g)))).div eight (by norm_num)
  simp only [sub_self,mul_zero,zero_mul,zero_pow (by decide : 2≠0),zero_div,add_zero] at r
  convert r using 1
  have e₁:=TurnZero.second v
  simp only [N,kinetic,TurnZero.torque,U] at e₁ ⊢
  field_simp [v.data.nz]
  linear_combination -e₁

end
end Three.TurnMild
