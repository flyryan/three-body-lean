import ExitHermiteRow

/-! One functional on the quadratic residual rules out exact integration. -/
namespace Three.ExitHermite
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


def test (a b h : K) (r : Row K) :=
  (a-b)*r 0-a*h*r 1+a*(b^2+h^2-a*b)*r 2

omit [CharZero K] in
theorem cancel {r : Row K} (e : allowed a b h (r 0) (r 1) (r 2)) : test a b h r=0 := by
  obtain ⟨k,t,p,q⟩:=e
  rw [test,t,p,q]
  ring

omit [CharZero K] in
theorem opposite {r : Row K} (e : allowed a b h (r 0) (r 1) (r 2)) : test (-a) b h r=0 := by
  apply cancel
  simpa only [allowed,neg_sq] using e

omit [CharZero K] in
theorem combine (a b h u v : K) (r t : Row K) :
    test a b h (u • r + v • t)=u*test a b h r+v*test a b h t := by
  simp only [test,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.ExitHermite
