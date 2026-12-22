import IsoParametersPoles

/-! Stationarity and homogeneity in the coefficient field. -/
namespace Three.IsoParameters
noncomputable section
open IsoCover LinePole LogPole LineField Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {x y : E} {N : ℕ} {c : ℕ → E} {k j h r s : K}


structure Input (δ : K → K) (k j h r s : K) : Prop extends Shape k j where
  dk : δ k = 0
  dj : δ j = 0
  dh : δ h = 0
  dr : δ r = -r
  ds : δ s = -s
  nr : r ≠ 0
  ns : s ≠ 0

omit [CharZero K] in
lemma Input.freeze (g : Input δ k j h r s) (d : Law δ) :
    δ (shift k j) = 0 ∧ δ (scale k j) = 0 := by
  have w : δ (j^2)=0 := by rw [sq,prodD d,g.dj];ring
  have z : δ (k^2)=0 := by rw [sq,prodD d,g.dk];ring
  simp only [shift,scale,div_eq_mul_inv,prodD d,d.add,d.one,z,g.dk,
    LineResidue.inv d (pow_ne_zero _ g.nj),w]
  simp

lemma Input.fixed (g : Input δ k j h r s) (d : Law δ) :
    IsoCover.Fixed δ (shift k j) (scale k j) h (plus k j) (minus k j) (r/scale k j) s := by
  obtain ⟨c,e⟩:=g.freeze d
  obtain ⟨m,n,i,w⟩:=g.avoid
  refine ⟨c,e,g.dh,?_,?_,?_,g.ds,g.distinct,g.poles.1,g.poles.2,m,n,i,w,
    g.read_ends.1,g.read_ends.2,?_,?_,g.nonzero,div_ne_zero g.nr g.nonzero,g.ns⟩
  · rw [plus,d.add,d.neg,g.dk,g.dj,neg_zero,zero_add]
  · rw [minus,d.sub,d.neg,g.dk,g.dj,neg_zero,sub_zero]
  · rw [div_eq_mul_inv,prodD d,LineResidue.inv d g.nonzero,e,g.dr]
    ring
  · rw [g.read_poles.1]
    exact neg_ne_zero.mpr one_ne_zero
  rw [g.read_poles.2]
  exact neg_ne_zero.mpr one_ne_zero
end
end Three.IsoParameters
