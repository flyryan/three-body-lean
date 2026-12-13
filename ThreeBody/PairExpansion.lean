module

public import ThreeBody.PairRemainder
public import ThreeBody.PowerSecond

/-! # An exact remainder for the quadratic expansion of the torque -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

def angularTail (b x : ℝ) :=
  (1-b*x)*(10 - 15*x + 6*x^2)/(1-x)^3 - 6*b
def cubicTail (y : ℝ) := (1 + 2*y + 3*y^2) / y^3
def fourthTail (y : ℝ) := (1 + y + y^2 + y^3) / y^4
def linearTerm (b a : ℝ) := 9*b+(6-12*b)*a
def quadraticTerm (b a : ℝ) :=
  18*b^2 + (24*b-48*b^2)*a + (10-30*b+30*b^2)*a^2

def terms (b x y a q v : ℝ) :=
  9*v + 3*q^2*cubicTail y + (6-3*b)*a*q*fourthTail y + a^2*angularTail b x / y^5

lemma terms_at (b a : ℝ) :
    terms b 0 1 a (b*(1-a)) 0 = quadraticTerm b a := by
  unfold terms cubicTail fourthTail angularTail quadraticTerm
  norm_num
  ring

lemma angular_split (b : ℝ) (hx : x < 1) :
    (1-b*x)*(x^2-3*x+3)/(1-x)^3 = 3 + (6-3*b)*x + x^2*angularTail b x := by
  have := sub_pos.mpr hx
  unfold angularTail
  field_simp
  ring

lemma cubic_split (hy : 0 < y) :
    1 / y^3 = 1 + 3*(1-y) + (1-y)^2*cubicTail y := by
  unfold cubicTail
  field_simp
  ring

lemma fourth_split (hy : 0 < y) :
    1 / y^4 = 1 + (1-y)*fourthTail y := by
  unfold fourthTail
  field_simp
  ring

lemma torque_split (M : Masses) (hx : x < 1) (hy : 0 < y) (he : x*y = d*a) :
    torque M x y = thirdGM M * (3 * (1/y^3) +
      (6-3*share M)*d*a*(1/y^4) + d^2 * a^2 * angularTail (share M) x / y^5) := by
  rw [show torque M x y = thirdGM M * ((1-share M*x)*(x^2-3*x+3)/(1-x)^3)/y^3 by
    unfold torque arm; simp only [div_eq_mul_inv,mul_inv];ring,angular_split _ hx,
    mul_assoc (6-3*share M) d a,← mul_pow,← he]
  field_simp

lemma terms_eq (M : Masses) (hx : x < 1) (hy : 0 < y) (he : x*y = d*a)
    (hq : 1-y = d*q) (hv : q = share M * (1-a) + d*v) :
    torque M x y - 3 * thirdGM M - thirdGM M * linearTerm (share M) a * d =
    thirdGM M * terms (share M) x y a q v * d^2 := by
  rw [torque_split M hx hy he,cubic_split hy,fourth_split hy,hq]
  unfold terms linearTerm
  linear_combination 9 * thirdGM M * d * hv

end ThreeBody.Release.EndGap
