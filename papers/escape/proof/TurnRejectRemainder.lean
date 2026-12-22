import TurnRejectForcing

/-! The nonlinear terms vanish after division by the cube. -/
namespace Three.TurnReject
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnProduct TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "wt" => w/z^2
local notation "at₁" => b*w
local notation "X" => (b*w-1/2)
local notation "Y" => (pt-2)
local notation "D₀" => supply z (P.i T) (P.i S) w
local notation "d₀" => (8*z + spinBack z (P.i T) (P.i S)*wt)
local notation "G₀" => (at₁*(pt^2+2*pt)-pt*D₀-pt*d₀+P.i e*z-P.i T*wt)
open TurnVoid
local notation "C₀" => ((24-2*pt)*(spinBack z (P.i T) (P.i S)*wt)+2*at₁*(pt^2+2*pt)-2*pt*D₀-2*P.i T*wt)
local notation "R₀" => (12*X+Y)
include v


theorem remainder (p : Flat P z pt 2) (u : Flat P z at₁ (1/2)) :
    Value P ((2*(3-pt)*X*Y - Y^2 + (z^2-2*X*band z)*H Y)/z^3) 0 := by
  have two : Flat P z 2 (2:K):=by simpa [map_ofNat] using Flat.const P z 2
  have three : Flat P z 3 (3:K):=by simpa [map_ofNat] using Flat.const P z 3
  have h : Flat P z X 0:=by simpa [map_ofNat] using u.sub (Flat.const P z (1/2))
  have y : Flat P z Y 0:=by simpa using p.sub two
  have k : Flat P z (2*(3-pt)*X) 0 :=by simpa using (two.mul (three.sub p)).mul h
  have l : Flat P z (z^2-2*X*band z) 0:=by
    simpa using (Flat.of_jet v.data (TurnJet.Jet.sq P z)).sub ((two.mul h).mul (band_flat v))
  simpa only [← sub_div,← add_div,← sq,sub_zero,zero_add] using
    ((tiny v.data k y).sub (tiny v.data y y)).add (tiny v.data l (y.deriv v.data))

theorem cubic (p : Flat P z pt 2) (u : Flat P z at₁ (1/2)) (k : Flat P z wt a) :
    Value P ((H (R₀+P.i (18*T*a+4)*z^2) - 3*(R₀+P.i (18*T*a+4)*z^2))/z^3)
      (2*(e+80)) := by
  have n : Value P 192 (192:K):=by simpa using P.nat 192
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have m : Value P 16 (16:K):=by simpa using P.nat 16
  have d:=(n.add (two.mul (P.const e))).sub (m.mul (p.value v.data))
  rw [adjust v,add_div,add_div,mul_div_cancel_right₀ _ (pow_ne_zero 3 v.data.nz)]
  have f : z^2*(C₀-P.i (18*T*a+4))/z^3=(C₀-P.i (18*T*a+4))/z := by field_simp [v.data.nz]
  rw [f]
  convert ((((leading v p u k).first v.data).add d).add (remainder v p u)) using 1
  ring

end
end Three.TurnReject
