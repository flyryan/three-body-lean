import IsoAlgebraFinal

/-! Eliminate the scaled radial speed from two first-order equations. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {D : E → E} {R b e s γ g f A d : E}


def tidal (R : E) := 1-8/R^3
def radial (e R : E) := -1-e/R^3

theorem quotient (l : Law D) {x y : E} (n : y≠0) :
    D (x/y) = D x/y - x*D y/y^2 := by
  rw [div_eq_mul_inv x,prodD l,LineResidue.inv l n]
  field_simp
  ring

theorem rate (l : Law D) (r : D R=1) (n : R≠0) :
    D (tidal R)=24/R^4 := by
  rw [tidal,l.sub,l.one,quotient l (pow_ne_zero 3 n),LineWall.digit l,powerD l,r]
  field_simp
  ring

theorem acceleration (l : Law D) (r : D R=1) (n : R≠0)
    (p : D b=R*(2*tidal R-d)) :
    D (D b) = (2*tidal R-d)+R*(48/R^4-D d) := by
  rw [p,prodD l,r,l.sub,prodD l,LineWall.digit l,rate l r n]
  ring

end
end Three.IsoRatio
