import LineWallSymmetric
import LineWallNearTest
import LineWallOuterTest

/-! The cubic restrictions at both types of binary direction for a harmonic triple. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}
variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem Near.relation (t : Near P H z F a b c d e f) (bc : b+c ≠ 0)
    (balance : b*(a+c) = a*c) :
    (b+c)*e-2*c*d = 16*(b+c)^2*(a+b+c) :=
  NearTest.relation t bc balance

theorem Outer.relation (t : Outer P H z F a b c d e f) (ac : a+c ≠ 0)
    (balance : b*(a+c) = a*c) :
    (a+c)*e+2*c*d = 16*(a+c)*(a-c)*(a+b+c) :=
  OuterTest.relation t ac balance

end
end Three.LineWall
