import TurnVoidValues

/-! The linearized determinant has no positive root below two. -/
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


theorem unique (p : Value P pt 2) (u : Value P at₁ (1/2)) (w₀ : Value P wt a)
    (lo : 0<q) (hi : q<2) (o : Value P (z^2/W) 0)
    (x : Read P H W X q i) (y : Read P H W Y q j) : i=0 ∧ j=0 := by
  have n : Value P 2 (2:K):=by simpa using P.nat 2
  have r:=TurnLeading.row x y.val o P.one (n.add p)
    (P.one.div n (by norm_num)) (n.mul (d_at v w₀)) (first_row v)
  have s:=TurnLeading.row y x.val o (u.mul (band_at v))
    ((p.add P.one).div n (by norm_num)).neg ((p.pow 2).add p).neg
    (g_at v p u w₀) (second_row v)
  have det : ((q:K)-3)*((q:K)+2)≠0:=by
    exact_mod_cast (show (q-3)*(q+2)≠0 by apply mul_ne_zero <;> linarith)
  have h : i=0:=by
    refine (mul_eq_zero.mp (show ((q:K)-3)*((q:K)+2)*i=0 from ?_)).resolve_left det
    linear_combination ((q:K)+3)*r+s
  subst i
  exact ⟨rfl,by linear_combination -2*r⟩

end
end Three.TurnVoid
