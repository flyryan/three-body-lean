import TurnRejectRemainder

/-! The resonance contradicts the positive physical mass parameter. -/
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


theorem impossible (p : Value P pt 2) (u : Value P at₁ (1/2)) : False := by
  obtain ⟨a,_,w₀⟩:=normalized v p
  obtain ⟨l,j,y⟩:=flat v p u w₀
  have f:=v.data.residue 3 (R₀+P.i (18*T*a+4)*z^2) (2*(e+80))
    (by simpa using cubic v j l y)
  exact mul_ne_zero (by norm_num) v.nores f

theorem no_zero (l : Value P w 0) : False := by
  obtain ⟨r,lo,p⟩:=v.data.positive l v.nw
  rcases options v p (TurnProduct.zero v l) with ⟨k,_⟩|⟨rfl,g⟩
  · linarith
  · exact impossible v (by simpa using p) g

end
end Three.TurnReject
