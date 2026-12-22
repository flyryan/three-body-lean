import IsoCoverData

/-! Differentiation of the separated pole pairs. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t
omit [CharZero K] [CharZero E] in
lemma fixed_gap (d : δ u=0) :
    D (gap φ u) = 1 ∧ Z (gap φ u)=0 := by
  rw [gap,map_sub,t.dx.sub,t.dy.sub,t.variable.1,t.variable.2,(t.value _).1,(t.value _).2,d]
  simp

omit [CharZero K] [CharZero E] in
lemma fixed_pair (d : δ u=0) (e : δ v=0) (f : δ r= -r) :
    Z (pair φ u v r) = -pair φ u v r := by
  have i:=mul_ne_zero (nz_gap t.inj u) (nz_gap t.inj v)
  rw [pair,div_eq_mul_inv,prodD t.dy,LineResidue.inv t.dy i,prodD t.dy,
    prodD t.dy,(fixed_gap t d).2,(fixed_gap t e).2,(t.value _).2,t.variable.2,f,map_neg,map_neg]
  ring

omit [CharZero K] [CharZero E] in
lemma fixed_base (d : δ a=0) (e : δ b=0) : Z (base φ a b)=0 := by
  rw [base,t.dy.add,prodD t.dy,t.dy.add,LineResidue.inv t.dy (nzX t.inj),
    (t.value _).2,(t.value _).2,d,e,t.variable.2]
  simp

omit [CharZero K] [CharZero E] in
lemma homogeneity (g : Fixed δ a b h u v r s) : Z (field φ u v r s) = -field φ u v r s := by
  rw [field,t.dy.add,fixed_pair t g.du g.dv g.dr,
    fixed_pair t t.dz.one (by rw [t.dz.neg,t.dz.one,neg_zero]) g.ds,neg_add]

omit [CharZero K] [CharZero E] in
lemma speed (a b : K) : D (base φ a b) = φ (C b)*(1-((φ X)^2)⁻¹) := by
  rw [base,t.dx.add,prodD t.dx,(t.value _).1,(t.value _).1,t.dx.add,
      derivative_inv t,t.variable.1]
  ring
end
end Three.IsoCover
