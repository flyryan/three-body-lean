import IsoRatioOperator

/-! An explicit identity before imposing the first-order radial equation. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {D : E → E} {R b e s γ g f A d : E}


set_option maxHeartbeats 500000 in
theorem eliminate {V : E} (n : R≠0) (e b d : E) :
    IsoEquation.polynomial e R b (R*(2*tidal R-d))
      ((2*tidal R-d)+R*(48/R^4-V)) =
      -R^5*((R^2-1)*b*V-R*tidal R*(R^2-1)*d-R*radial e R*b+R*d*b) := by
  unfold IsoEquation.polynomial tidal radial
  field_simp
  ring

theorem solution (l : Law D) (r : D R=1) (n : R≠0)
    (p : D b=R*(2*tidal R-d))
    (y : (R^2-1)*b*D d=R*tidal R*(R^2-1)*d+R*radial e R*b-R*d*b) :
    Sol D R b e := by
  unfold Sol
  rw [acceleration l r n p,p,eliminate n,y]
  ring

end
end Three.IsoRatio
