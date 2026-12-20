import PlanarGapExclude

/-! The radial restriction must vanish for any stable polynomial with positive velocity degree. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart ι.range φ q) (d : Charted.Newton P ι.range w D)
include h d


lemma in_chart {p : UV K} (st : p∣D p) (nz : radial P.x P.r p≠0) :
    p=c (initial p) := by
  apply sky_constant h.toParameter h.tests.nt
  by_contra x
  obtain ⟨m,n,e,g,y,b,l,u,v,hg,hy,hb,ng,j⟩ := RadialOrder.reduction h d st nz
    (Nat.pos_of_ne_zero x)
  obtain ⟨A⟩ := h.action
  exact exclude h A l u d.spin v hg hy hb ng j

end
end Three.PlanarGap
