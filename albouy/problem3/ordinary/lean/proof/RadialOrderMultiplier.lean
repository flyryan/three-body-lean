import RadialOrderLinear

/-! The radial equation supplies both the scalar and its sharp degree bound. -/
namespace Three.RadialOrder
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart ι.range φ q) (d : Newton P ι.range w D)
include h d


theorem multiplier (n : radial P.x P.r p≠0) (eq : D p=f*p)
    (b : (sky φ q.t f).natDegree≤1) :
    ∃ (m : ℕ) (e : K), f=c ((m:K)*P.torque)+c e*P.wedge ∧
      2*m≤(sky φ q.t p).natDegree := by
  obtain ⟨J,j⟩ := h.model.along
  have u := restriction h.model d j p
  rw [eq,map_mul] at u
  have n' := h.tests.nt
  have k : (radial P.x P.r f).natDegree≤1 := by
    rw [sky_degree h.toParameter n'] at b
    exact (radial_degree h.model.good.xx _ _).trans b
  obtain ⟨m,v,t⟩ := multiplicity (byCoeff_law j.law) (prime h.model d.spin)
    (degree P w) (derivative h.model d.spin j) u.symm n k
  obtain ⟨e,a⟩ := decompose h.toParameter n' h.model.good b v
  refine ⟨m,e,a,?_⟩
  rw [sky_degree h.toParameter n']
  exact t.trans (radial_degree h.model.good.xx _ _)

end
end Three.RadialOrder
