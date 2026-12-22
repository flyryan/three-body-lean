import TurnFourthFinal

/-! Exact equations near a possible zero of order two. -/
namespace Three.TurnVoid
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
include v


omit [CharZero K] [CharZero E] in
theorem source_row : D₀=1-d₀*z^2 := by
  rw [supply,grav]
  field_simp [v.data.nz]
  ring

omit [CharZero K] in
theorem first_row :
    1*H X=(2+pt)*X+(1/2)*Y+2*d₀*z^2 := by
  have u : H (1/2)=0 := by simpa [map_ofNat] using v.data.fixed (1/2)
  rw [v.data.law.sub,u,TurnProduct.speed v,source_row v]
  ring

omit [CharZero K] in
theorem second_row :
    (at₁*band z)*H Y= -((pt+1)/2)*Y + -(pt^2+pt)*X + G₀*z^2 := by
  have u : H 2=0:=by simpa [map_ofNat] using v.data.fixed 2
  have r:=TurnProduct.radial v
  rw [TurnBack.row,lift,source_row v,band] at r
  rw [v.data.law.sub,u,source_row v,band]
  have h : wt*z^2=w:=div_mul_cancel₀ w (pow_ne_zero 2 v.data.nz)
  linear_combination r+P.i T*h

end
end Three.TurnVoid
