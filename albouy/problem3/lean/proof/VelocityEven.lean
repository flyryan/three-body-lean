import VelocityScale

namespace Three.ZPlane.Body.PlanarChart
noncomputable section
open Polynomial UV
variable {k K E : Type*} [Field k] [Field K] [Field E] [CharZero K]
  {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
  {D : UV K → UV K} (h : P.PlanarChart ι.range φ q) (d : P.Scaled ι.range D)
include h d

lemma both {p f : UV K} (e : D p=f*p)
    (b : (sky φ q.t f).natDegree≤1) :
    ∃ a : K, D (p*UV.reverse p)=c a*(p*UV.reverse p) := by
  refine ⟨initial (f+UV.reverse f),?_⟩
  rw [prodD d.law,d.reverse h.model,e,map_mul,←linear_even h.toParameter h.tests.nt b]
  ring

/-- Change the cofactor to a scalar, retaining nonvanishing on
the determinant locus. The degree of the result is at least two. -/
theorem even {p f : UV K} (nz : radial P.x P.r p≠0)
    (pos : 0<(sky φ q.t p).natDegree) (e : D p=f*p) :
    ∃ (g : UV K) (a : K), D g=c a*g ∧ radial P.x P.r g≠0 ∧ 2≤(sky φ q.t g).natDegree := by
  have np : p≠0 := by intro v;rw [v,map_zero] at nz;exact nz rfl
  obtain ⟨b,r,nb,u,v⟩ := h.rescale d np e
  obtain ⟨a,z⟩ := h.both d u v
  let w := c b*p
  have nc : radial P.x P.r w≠0 := by
    rw [show w=c b*p from rfl,map_mul,radial,at_c]
    exact mul_ne_zero (C_ne_zero.mpr nb) nz
  have nr : radial P.x P.r (UV.reverse w)≠0 := by
    intro k
    apply nc
    rw [←reverse_reverse w,reverse_radial,k,map_zero]
  refine ⟨w*UV.reverse w,a,z,?_,?_⟩
  · rw [map_mul];exact mul_ne_zero nc nr
  have s : 0<(sky φ q.t w).natDegree := by
    rw [show w=c b*p from rfl,map_mul,sky_c,natDegree_C_mul
      ((map_ne_zero_iff _ h.inj).mpr (C_ne_zero.mpr nb))]
    exact pos
  have b' := reverse_degree φ q.t w
  have u' : sky φ q.t w≠0 := fun t => by rw [t,natDegree_zero] at s;exact (lt_irrefl _) s
  have v' : sky φ q.t (UV.reverse w)≠0 := by
    intro t
    rw [t,natDegree_zero] at b'
    omega
  rw [map_mul,natDegree_mul u' v',b']
  omega

end
end Three.ZPlane.Body.PlanarChart
