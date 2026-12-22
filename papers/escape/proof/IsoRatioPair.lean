import IsoRatioEliminate

/-! The first-order law with the signed altitude ratio retained. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {D : E → E} {R b e s γ g f A d : E}


theorem ratio_step (l : Law D) (v : R^2-1=γ*s^2)
    (k : γ≠0) (m : b≠0) (a : s≠0)
    (h : D s=R/(γ*s))
    (p : D A=R*tidal R*A/b+R*radial e R/(γ*s)) :
    (R^2-1)*b*D (A/s)=
      R*tidal R*(R^2-1)*(A/s)+R*radial e R*b-R*(A/s)*b := by
  rw [quotient l a,h,p,v]
  field_simp

theorem pair (l : Law D) (r : D R=1) (n : R≠0) (v : R^2-1=γ*s^2)
    (k : γ≠0) (m : b≠0) (a : s≠0)
    (h : D s=R/(γ*s)) (p : D A=R*tidal R*A/b+R*radial e R/(γ*s))
    (y : D b=R*(2*tidal R-A/s)) :
    Sol D R b e :=
  solution l r n y (ratio_step l v k m a h p)

end
end Three.IsoRatio
