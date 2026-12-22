import RadialOrderRestrict

/-! An affine cofactor constant on the determinant line differs by a scalar times that line. -/
namespace Three.RadialOrder
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K : Type*} [Field K] {P : Body K} {w : K} {S : Subring K} {J : K → K}
    {D : UV K → UV K} {p f : UV K}
variable {E : Type*} [Field E] {φ : K[X] →+* E} {t : E}
    (h : Parameter φ) (n : t≠0) (v : P.Good)
include h n v


lemma decompose {a : K} (b : (sky φ t f).natDegree≤1)
    (r : radial P.x P.r f=C a) :
    ∃ e : K, f=c a+c e*P.wedge := by
  have u : radial P.x P.r (f-c a)=0 := by
    rw [map_sub,r,radial,at_c,sub_self]
  obtain ⟨g,s⟩ := v.wedge_dvd u
  have m : (sky φ t g).natDegree=0 := by
    by_cases d : g=0
    · rw [d,map_zero,natDegree_zero]
    have wz := (map_ne_zero_iff _ (sky_injective h n)).mpr v.wedge_ne
    have gz := (map_ne_zero_iff _ (sky_injective h n)).mpr d
    have e : (sky φ t (f-c a)).natDegree≤1 := by
      rw [map_sub,sky_c]
      exact (natDegree_sub_le _ _).trans (max_le b (by simp))
    have w : (sky φ t P.wedge).natDegree=1 := (sky_degree h n _).trans v.polar_degree
    rw [s,map_mul,natDegree_mul wz gz,w] at e
    omega
  exact ⟨initial g,by rw [←sky_constant h n m];linear_combination s⟩

end
end Three.RadialOrder
