import ObliqueScale

/-! Squaring after normalization preserves the determinant test and ensures at least two degrees. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart ι.range φ q) (d : Newton P ι.range w D)
include h d


theorem normalize {p : UV K} (nz : radial P.x P.r p≠0)
    (pos : 0<(sky φ q.t p).natDegree) (e : p∣D p) :
    ∃ g f : UV K, D g=f*g ∧ radial P.x P.r g≠0 ∧
      2≤(sky φ q.t g).natDegree ∧ (sky φ q.t f).natDegree≤1 := by
  have np : p≠0 := by intro v;rw [v,map_zero] at nz;exact nz rfl
  obtain ⟨a,s⟩ := e
  obtain ⟨b,r,nb,u,v⟩ := rescale h d np (s.trans (mul_comm _ _))
  let t := c b*p
  have nc : radial P.x P.r t≠0 := by
    rw [show t=c b*p from rfl,map_mul,radial,at_c]
    exact mul_ne_zero (C_ne_zero.mpr nb) nz
  refine ⟨t*t,r+r,?_,?_,?_,?_⟩
  · change D t=r*t at u
    rw [prodD d.law,u]; ring
  · rw [map_mul];exact mul_ne_zero nc nc
  · have degree : 0<(sky φ q.t t).natDegree := by
      rw [show t=c b*p from rfl,map_mul,sky_c,natDegree_C_mul
        ((map_ne_zero_iff _ h.inj).mpr (C_ne_zero.mpr nb))]
      exact pos
    have m : sky φ q.t t≠0 := fun a => by rw [a,natDegree_zero] at degree;exact (lt_irrefl _) degree
    rw [map_mul,natDegree_mul m m]
    omega
  · rw [map_add]
    exact (natDegree_add_le _ _).trans (max_le v v)

end
end Three.Oblique
