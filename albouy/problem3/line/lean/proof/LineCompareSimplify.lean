import LineCompareTest

/-! The two contributions from the other poles combine into one constant -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


def pair (A B : Ray K) : K := B.r*(A.a+B.a)/(A.a-B.a)
def total (A B F : Ray K) : K := pair A B + pair A F

lemma reduce (w : z ≠ 0) (e : A.a ≠ B.a) :
    (A.a^2-B.a^2)*B.r*((A.a-B.a)*z)⁻¹^2 = pair A B/z^2 := by
  have nz := sub_ne_zero.mpr e
  unfold pair
  field_simp
  ring

lemma simplify (g : LineTriple.Good δ z b A B F) (d : Law δ) (s k : K) (N : ℕ) :
    outcome δ z s k N A B F =
      A.a*(2*s-z*δ s) - δ k + (N:K)*total A B F/z^2 := by
  unfold outcome total
  linear_combination (N:K) * (reduce (g.nz d) g.lm) + (N:K) * (reduce (g.nz d) g.rl.symm)

end
end Three.LineCompare
