import TurnFourthEnergy

/-! The determinant for a first correction at an order-four pole. -/
namespace Three.TurnFourth
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnHigh TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
local notation "mc" => mass z (P.i γ) (ratio H w)
include v


omit [CharZero K] [CharZero E] in
theorem first_row (u : Value P iv a) (x : Read P H W (iv-P.i a) l i)
    (y : Value P ((pt+4)/W) j) : l*i= -(j*a) := by
  have g:=x.dot
  rw [v.data.law.sub,v.data.fixed,sub_zero] at g
  have k:= (y.mul u).neg
  rw [div_mul_eq_mul_div,← neg_div] at k
  have d : H iv= -((pt+4)*iv) := by
    have n:=inv_ne_zero (mul_ne_zero (pow_ne_zero 4 v.data.nz) v.nw)
    rw [← neg_mul]
    apply (div_eq_iff n).mp
    change ratio H iv = _
    rw [LineTame.ratio_inv v.data.law (mul_ne_zero (pow_ne_zero 4 v.data.nz) v.nw),
      LinePole.product v.data.law (pow_ne_zero _ v.data.nz) v.nw,LinePole.power v.data.law v.data.nz,
      show ratio H z=1 by rw [ratio,v.data.hz,div_self v.data.nz],mul_one]
    push_cast
    rw [add_comm]
  rw [← d] at k
  exact g.unique k

theorem second_row (t : T=0) (p : Value P pt (-4)) (u : Value P iv a)
    (b₀ : 9*c= -S) (a₀ : a=8*c) (o : Value P (z^2/W) 0)
    (g : Scale P H W l) (x : Value P ((iv-P.i a)/W) i) (y : Value P ((pt+4)/W) j) :
    (l+2)*c*j= -3*i := by
  have k:=g.read v.data (energy v t p u b₀ o y)
  have n : Value P 2 (2:K):=by simpa using P.nat 2
  have m:=k.dot.add (n.mul k.val)
  have h:=n.neg.mul (drift v u o x)
  have f : a+S= -c:=by linear_combination a₀+b₀
  rw [v.data.law.sub,v.data.fixed,sub_zero,← mul_div_assoc,←add_div] at m
  rw [f,map_neg,← mul_div_assoc] at h
  have d : (H bt+2*(bt-P.i c))/W=(-2)*(influx z (P.i S) iv- -P.i c)/W := by
    congr 1
    linear_combination TurnHigh.speed v t
  rw [d] at m
  linear_combination 3/2*(m.unique h)

end
end Three.TurnFourth
