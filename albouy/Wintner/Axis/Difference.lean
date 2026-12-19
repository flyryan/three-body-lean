module

public import Axis.Regular

/-! Uniform quadratic remainder along a chord. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


theorem chord_identity {a d u : E} (nx : d≠0) (ny : u≠0)
    (hx : (1-a^2)*d^2=1-x^2) (hy : (1-a^2)*u^2=1-y^2) :
    (x*(1-x^2)*d⁻¹^3-y*(1-y^2)*u⁻¹^3-(x-y)*d⁻¹^3)*(d^3*u*(d+u)) =
    (x-y)*(y*(x+y)*d^2-x^2*u*(d+u)) := by
  have p : (1-a^2)*(u^2-d^2)=x^2-y^2 := by rw [mul_sub,hy,hx];ring
  rw [show x*(1-x^2)*d⁻¹^3-y*(1-y^2)*u⁻¹^3-(x-y)*d⁻¹^3 =
    (y*(1-x^2)*(u-d)-x^2*(x-y)*u)/(d^3*u) by
      field_simp
      linear_combination y*d*(d^2*hy-u^2*hx)]
  rw [←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ nx) ny)]
  rw [←hx]
  linear_combination y*d^2*p

namespace Regular
variable [IsAlgClosed E] [CharZero E] {a : E}

theorem pair (k : Regular B a) (h : Zone v B) (hx : v (x-a)<1) (hy : v (y-a)<1) :
    Approx v (v (x-y)) (res v a x) (res v a y) := by
  have rx := k.root h hx
  have ry := k.root h hy
  have u := plus_unit h (rx.error.trans_lt hx) (ry.error.trans_lt hy)
  have X := mild hx (h.le k.mem)
  have Y := mild hy (h.le k.mem)
  refine ⟨?_,rx.left,ry.left⟩
  have eq : (1-a^2)*((res v a x - res v a y)*(res v a x + res v a y)) =
      (y-x)*(x+y) := by
    rw [mul_comm (res v a x - _),←sq_sub_sq,mul_sub,k.square h hx,k.square h hy]
    ring
  have ve := congrArg v eq
  rw [map_mul,k.den h,one_mul,map_mul,u,mul_one] at ve
  rw [ve]
  exact noAmplify' (le_of_eq (v.map_sub_swap _ _)) (v.map_add_le X Y)

theorem chord (k : Regular B a) (h : Zone v B) (hx : v (x-a)<1) (hy : v (y-a)<1) :
    v (reg v a x-reg v a y-(x-y)*dg v a x) ≤ v (x-y)^2 := by
  have rx := k.root h hx
  have ry := k.root h hy
  have u := plus_unit h (rx.error.trans_lt hx) (ry.error.trans_lt hy)
  have e := congrArg v (chord_identity (unit_nz (k.unit h hx)) (unit_nz (k.unit h hy))
    (k.square h hx) (k.square h hy))
  rw [map_mul,map_mul,map_mul,map_pow,k.unit h hx,k.unit h hy,u,one_pow,one_mul,one_mul,
    mul_one] at e
  unfold reg dg
  rw [e,pow_two (v (x-y))]
  apply bmul le_rfl
  have d := k.pair h hx hy
  have A := Approx.const (r:=v (x-y)) (mild hx (h.le k.mem))
  have H : Approx v (v (x-y)) y x := ⟨switch le_rfl,mild hy (h.le k.mem),A.left⟩
  have T := (H.mul (A.add H)).mul ((Approx.const d.left).pow 2)
  have V := ((A.pow 2).mul d.symm).mul ((Approx.const d.left).add d.symm)
  apply err_trans T.error
  convert switch V.error using 2
  ring
end Regular
end Axis
