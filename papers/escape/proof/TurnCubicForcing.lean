import TurnCubicRadial

/-! The second cubic forcing in the order-five branch. -/
namespace Three.TurnCubic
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
  (g : Value P w 0) (p : Value P (ratio (logD D z) w) 5) (k : Value P (L z w b) (8/3))
local notation "xx" => Atz - 8/3
local notation "yy" => pt - 5
open TurnFive
include v


include p g k in
theorem second_force :
    Value P ((-8/3*Hz (yy)-(40/3)*(yy)-15*(xx)-(P.i e-40/3)*z^2)/z^3) 5 := by
  obtain ⟨s,r⟩:=second_order v g p k
  have d:=v.data.vanish
  have c:=TurnZero.gap v
  have eight : Value P 8 (8:K):=by simpa using P.nat 8
  have three : Value P 3 (3:K):=by simpa using P.nat 3
  have four : Value P 4 (4:K):=by simpa using P.nat 4
  have a₁:=eight.div three (by norm_num)
  have f:=(((s.val.neg.mul c).sub a₁).mul r.dot).add
    ((eight.sub (a₁.mul ((p.add four).sub r.val))).mul r.val)
  have l:=((((p.pow 2).sub p).neg.add ((p.add three).mul r.val)).mul s.val)
  have m:=((d.pow 2).mul (P.one.sub ((P.const T).mul g))).sub
    ((c.mul p).mul (P.one.sub ((spin_at v).mul g)))
  rw [identity v]
  simpa [TurnFive.tail,rhs] using (d.mul (f.add l)).add m

end
end Three.TurnCubic
