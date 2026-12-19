module

public import Axis.Bounds

/-! A finite binomial approximation for the chosen branch at 1. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


variable [CharZero E]
def bin (u : E) := 1-3*u/2+15*u^2/8-35*u^3/16

theorem plus_unit (h : Zone v B) (a : v (x-1)<1) (b : v (y-1)<1) : v (x+y)=1 := by
  apply same _ h.two
  rw [show x+y-2=(x-1)+(y-1) by ring]
  exact v.map_add_lt a b

set_option maxHeartbeats 800000 in
theorem bin_error (h : Zone v B) (a : v x<1) (b : v (y-1)<1)
    (eq : y^2*(1+x)^3=1) : v (y-bin x) ≤ v x ^ 4 := by
  have near : v (bin x-1)<1 := by
    rw [show bin x-1=x*(-3/2+15*x/8-35*x^2/16) by unfold bin; ring]
    apply littleMul a
    bnd h
  let f := (1225*x^5+1575*x^4-45*x^3+105*x^2-504*x-1260)/256
  have bf : v f ≤ 1 := by unfold f; bnd h
  have e : (y-bin x)*(y+bin x)*(1+x)^3 = -(x^4)*f := by
    unfold f bin
    linear_combination eq
  have ve := congrArg v e
  rw [map_mul,map_mul,plus_unit h b near,map_pow,spaced a,one_pow,mul_one,mul_one] at ve
  rw [ve]
  exact noAmplify' (bneg (le_of_eq (map_pow v x 4))) bf

def b₁ (a : E) := -3*a/2
def b₂ (a b : E) := 15*a^2/8-3*b/2
def b₃ (a b : E) := 15*a*b/4-35*a^3/16

set_option maxHeartbeats 700000 in
theorem two_terms (h : Zone v B) (a : v x ≤ 1) (b : v y ≤ 1)
    (l : v t<1) (n : v (z-1)<1) (eq : z^2*(1+(x*t+y*t^2))^3=1) :
    v (z-(1+b₁ x*t+b₂ x y*t^2+b₃ x y*t^3)) ≤ v t^4 := by
  have c : v (x*t+y*t^2) ≤ v t := by
    rw [show x*t+y*t^2=(x+y*t)*t by ring]
    apply noAmplify _ le_rfl
    bnd h
  refine err_trans ((bin_error h (c.trans_lt l) n eq).trans (pow_le_pow_left₀ zero_le c 4)) ?_
  rw [show bin (x*t+y*t^2)-(1+b₁ x*t+b₂ x y*t^2+b₃ x y*t^3) =
    t^4*(15*y^2/8-35*y*(3*x^2+3*x*y*t+y^2*t^2)/16) by unfold bin b₁ b₂ b₃; ring]
  apply noAmplify' (map_pow v t 4).le
  bnd h

end Axis
