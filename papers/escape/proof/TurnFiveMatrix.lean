import TurnMildFinal

/-! Two exact equations for the order-five branch before taking residues. -/
namespace Three.TurnFive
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
include v


def rhs (t w : E) := 1-t*w
def left (z p : E) := -(N z*(p^2-p)+p)
def right (z p : E) := 8*N z - 8/3*(N z*(p+4)+1)
def tail (z p t T w : E) := z^2*rhs T w-N z*p*rhs t w

omit [CharZero K] in
lemma first :
    1 * Hz (xx)=(1+pt)*(xx)+(8/3)*(yy)+(2*z*rhs tz w)*z^2 := by
  have f : Hz (8/3)=0:=by simpa only [map_div₀,map_ofNat] using v.data.fixed (8/3)
  rw [v.data.law.sub,f,TurnZero.first v,TurnZero.torque,U,rhs]
  ring

omit [CharZero K] in
lemma second :
    Atz*N z * Hz (yy)=right z pt*(yy)+left z pt*(xx)+
      (P.i e-40/3+z*tail z pt tz (P.i T) w)*z^2 := by
  rw [v.data.law.sub,LineWall.digit v.data.law 5]
  have t:=TurnZero.second v
  simp only [kinetic,TurnZero.torque,U,right,left,tail,rhs,N] at t ⊢
  linear_combination t

end
end Three.TurnFive
