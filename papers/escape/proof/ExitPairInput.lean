import ExitHermiteFinal

/-! A pair numerator, the polynomial primitive removed and its remaining quadratic. -/
namespace Three.ExitPair
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


def crossTerm (a b h c q t : K) :=
  c*(a*b+t*(t+h))+q*(a*(t+h)-b*t)

/-- Here x is the first diagonal product divided by the first signed height.
The last input w is the cross product divided by both signed heights. -/
def numerator (a b h c q m x y w t : K) :=
  (w*t*(t+h)+m*(c*t+q*a))*size a b h t -
  crossTerm a b h c q t * (-(a*x)*radius b (t+h)+((t+h)*m-y)*radius a t)

def part (a b h c q x w t : K) :=
  w*t*radius a t-x*((c*(a-b)-q*h)*t+a*(c*h+q*(a-b)))

def change (a b h c q x w t : K) :=
  w*(3*t^2+a^2)-x*(c*(a-b)-q*h)

def row (a b h c q m x y w : K) : Row K :=
  ![a*b*(b*q-c*h)*m+a*(b^2*c-(a-b)*h*q)*x+a*(b*c+h*q)*y-a^2*(b^2+h^2)*w,
    b*(c*(b-a)+h*q)*m+((a*b-a^2+h^2)*q+b*c*h)*x+
      (q*(a-b)+c*h)*y-h*(a^2-b^2-h^2)*w,
    b*q*m+(b*c+h*q)*x+c*y+(h^2-b^2)*w]

omit [CharZero K] in
theorem projection (a b h c q m x y w : K) :
    test a b h (row a b h c q m x y w) = -(a*b^2)*((a-b)^2+h^2)*w := by
  simp [test,row]
  ring

end
end Three.ExitPair
