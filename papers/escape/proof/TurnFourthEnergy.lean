import TurnFourthMass

/-! Extract the variation of the speed from energy, without differentiating it. -/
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


theorem energy (t : T=0) (p : Value P pt (-4)) (u : Value P iv a)
    (b₀ : 9*c= -S) (o : Value P (z^2/W) 0) (y : Value P ((pt+4)/W) j) :
    Value P ((bt-P.i c)/W) (2*c*j/3) := by
  have k : Value P mc 9:=by convert mass_at v p using 1;norm_num
  have l:=(weighted v u o).sub ((P.const c).mul (kinetic v p o y))
  have g : 9*P.i c= -P.i S:=by simpa [map_ofNat] using congrArg P.i b₀
  have d:=l.div k (by norm_num)
  convert d using 1
  · rw [← TurnHigh.level v t,show P.i S= -(9*P.i c) by rw [g,neg_neg]]
    rw [eq_div_iff (k.ne (by norm_num))]
    ring
  · ring

omit [CharZero K] [CharZero E] in
theorem drift (u : Value P iv a) (o : Value P (z^2/W) 0)
    (x : Value P ((iv-P.i a)/W) i) :
    Value P ((influx z (P.i S) iv - P.i (a+S))/W) i := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have eight : Value P 8 (8:K):=by simpa using P.nat 8
  have k:=v.data.vanish
  have f:=x.add (o.mul ((((P.const S).mul (two.sub (k.pow 2))).div
    ((band_at v).pow 2) (by norm_num)).sub ((eight.mul k).mul u)))
  rw [zero_mul,add_zero] at f
  convert f using 1
  rw [influx,grav,map_add,div_mul_eq_mul_div,←add_div]
  congr 1
  field_simp [v.nn,v.nw,v.data.nz]
  rw [band]
  ring

end
end Three.TurnFourth
