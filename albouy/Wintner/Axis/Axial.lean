module

public import Axis.Difference

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


def η (a : E) := a^2/(1-a^2)

def axial (v : Valuation E Γ) (t w : E) :=
  (1/(1+w))*(1+t)*((1-(2*t+t^2)*w)*(branch v (1-(2*t+t^2)*w))⁻¹^3)

namespace Regular
variable {a : E}
theorem eta_mem (k : Regular B a) : η a∈B :=
  B.div_mem (B.pow_mem k.mem _) (B.sub_mem B.one_mem (B.pow_mem k.mem _))

theorem frac_eq (k : Regular B a) (t : E) :
    (1-(a*(1+t))^2)/(1-a^2) = 1-(2*t+t^2)*η a := by
  unfold η; field_simp [k.nz]; ring

theorem radial_eq (k : Regular B a) (v : Valuation E Γ) (t : E) :
    reg v a (a*(1+t)) = a * axial v t (η a) := by
  have e : (1-a^2)*(1+η a)=1 := by unfold η; field_simp [k.nz];ring
  have f : 1/(1+η a)=1-a^2 := (div_eq_iff (right_ne_zero_of_mul (e ▸ one_ne_zero))).mpr e.symm
  unfold reg axial dg res
  rw [k.frac_eq t,f,←k.frac_eq t];field_simp [k.nz]

variable [CharZero E] [IsAlgClosed E]
set_option maxHeartbeats 1200000 in
theorem radial_cubic (k : Regular B a) (h : Zone v B) (l : v t<1) :
    v (reg v a (a*(1+t))-(a*(1-a^2)+a*t+(a*η a*(3/2))*t^2+
      (a*(η a+5*(η a)^2)/2)*t^3)) ≤ v t^4 := by
  have ha := h.le k.mem
  have he := h.le k.eta_mem
  have n : v (a*(1+t)-a)<1 := by
    rw [show a*(1+t)-a=a*t by ring]
    exact mulLittle ha l
  have e : dg v a (a*(1+t))^2*(1+(-2*η a*t+(-η a)*t^2))^3=1 := by
    let d := res v a (a*(1+t))
    have R : d^2=1+(-2*η a*t+(-η a)*t^2) := by
      rw [show d^2=(1-(a*(1+t))^2)/(1-a^2) from (choose_branch ((k.frac h n).trans_lt n)).1,
        k.frac_eq t]
      ring
    change (d⁻¹ ^ 3)^2 * _ = _
    rw [←R,←pow_mul,mul_comm 3 2,pow_mul,inv_pow,←mul_pow,inv_mul_cancel₀,one_pow]
    exact pow_ne_zero _ (unit_nz (k.unit h n))
  have err := kproduct h l (a:=a*(1-a^2)) (b:=a-3*a^3) (c:=-3*a^3) (d:=-a^3)
    (by bnd h) (by bnd h) (by bnd h) (by bnd h) (by bnd h : v (-2*η a)≤1) (bneg he)
    ((k.deriv h n).error.trans_lt n) e
  convert err using 2
  unfold reg b₁ b₂ b₃ η
  field_simp [k.nz]
  ring
end Regular
end Axis
