module

public import Axis.Limits

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


variable {a b c d : E}

theorem truncate3 (k : v (x-(a+b*y+c*y^2+d*y^3)) ≤ v y^4) (u : v y≤1) (w : v d≤1) :
    v (x-(a+b*y+c*y^2)) ≤ v y^3 := by
  apply err_trans (k.trans (weaker u (by decide : 3≤4)))
  rw [add_sub_cancel_left]
  exact noAmplify w (map_pow v y 3).le

theorem truncate2 (k : v (x-(a+b*y+c*y^2)) ≤ v y^3) (u : v y≤1) (w : v c≤1) :
    v (x-(a+b*y)) ≤ v y^2 := by
  apply err_trans (k.trans (weaker u (by decide : 2≤3)))
  rw [add_sub_cancel_left]
  exact noAmplify w (map_pow v y 2).le

theorem truncate1 (k : v (x-(a+b*y)) ≤ v y^2) (u : v y≤1) (w : v b≤1) :
    v (x-a) ≤ v y := by
  have q := weaker u (by decide : 1≤2)
  rw [pow_one] at q
  apply err_trans (k.trans q)
  rw [add_sub_cancel_left]
  exact noAmplify w le_rfl

variable [CharZero E] [IsAlgClosed E]

theorem cube_axis (h : Zone v B) (a : v t<1) :
    v (cube v t 0-(1+(-3/4)*t+(15/32)*t^2+(-35/128)*t^3)) ≤ v t^4 := by
  have n := (cube_base h a).error.trans_lt a
  have e := cube_eq h a (by simp : v 0<1)
  simp only [square,add_zero,mul_one,one_mul] at e
  have b := bin_error h ((bdiv le_rfl h.two).trans_lt a) n e
  convert b.trans (pow_le_pow_left₀ zero_le (bdiv le_rfl h.two) 4) using 2
  unfold bin
  ring

theorem F_axis (h : Zone v B) (a : v t<1) :
    v (F₀ v t-(1+(3/4)*t+(-5/32)*t^2)) ≤ v t^3 := by
  have e := product_error a.le (a:=(1:E)) (b:=3/2) (c:=1/2) (d:=0)
    bone (by bnd h) (by bnd h) bzero (cube_axis h a) (by bnd h) (by bnd h) (by bnd h)
  convert truncate3 e a.le (by bnd h) using 2
  unfold F₀ pA
  ring

theorem G_axis (h : Zone v B) (a : v t<1) :
    v (G₀ v t-(-1/2+(3/8)*t)) ≤ v t^2 := by
  have e := truncate2 (truncate3 (cube_axis h a) a.le (by bnd h)) a.le (by bnd h)
  convert noAmplify' e (show v (-1/2:E)≤1 by bnd h) using 2
  unfold G₀
  ring
end Axis
