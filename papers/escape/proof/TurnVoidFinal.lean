import TurnVoidLeading

/-! All three normalized coordinates agree with constants through order one. -/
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


theorem flat (p : Value P pt 2) (u : Value P at₁ (1/2)) (w₀ : Value P wt a) :
    Flat P z at₁ (1/2) ∧ Flat P z pt 2 ∧ Flat P z wt a := by
  have d : Value P X 0:=by
    have n : Value P 2 (2:K):=by simpa using P.nat 2
    simpa using u.sub (P.one.div n (by norm_num))
  have y : Value P Y 0:=by
    have n : Value P 2 (2:K):=by simpa using P.nat 2
    simpa using p.sub n
  obtain ⟨l,j⟩:=TurnLeading.bound (n:=2) v.data d y (by
    intro W q i j lo hi _ o x y
    exact unique v p u w₀ lo (by simpa using hi) o x y)
  have f : Flat P z at₁ (1/2):= ⟨u.reg,P.constant _,by simpa [map_ofNat] using l⟩
  have g : Flat P z pt 2:= ⟨p.reg,P.constant _,by simpa [map_ofNat] using j⟩
  refine ⟨f,g,?_⟩
  obtain ⟨i,y₀⟩:=v.data.full _ j
  have r : Value P (H wt/z^2) (i*a):=by
    convert y₀.mul w₀ using 1
    rw [LineTame.split v.data.nz v.data.law v.data.hz,ratio]
    push_cast
    field_simp [v.nw,v.data.nz]
  exact ⟨w₀.reg,P.constant _,(TurnMild.integrate v.data (by decide) w₀ r).reg⟩

end
end Three.TurnVoid
