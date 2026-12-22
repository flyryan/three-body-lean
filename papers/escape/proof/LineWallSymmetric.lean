import LineWallSide3
import LineWallSide4
import LineWallFar4

/-! Incompatibility when the outside masses are one and the middle mass is one half. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem Side.relation (t : Side P H z F d e f) :
    e = 4*d/3+60 ∧ f = 4*d/9+100/3 :=
  ⟨Side3.relation t,Side4.relation t⟩

theorem Far.relation (t : Far P H z F d e f) : f = d/4+30 :=
  Far4.relation t

/-- The two adjacent charts reverse d,f. At the third chart the original
polynomial d+es+fs² has constant term d-e+f. -/
theorem moment_conflict (r : e = 4*d/3+60 ∧ f = 4*d/9+100/3)
    (l : e = 4*f/3+60 ∧ d = 4*f/9+100/3)
    (u : f = (d-e+f)/4+30) : False := by
  have j : (1:K) = 0 := by
    linear_combination r.1/112 - 3*r.2/70 - 9*l.1/560 + u/35
  exact one_ne_zero j

end
end Three.LineWall
