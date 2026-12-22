import IsoCoverCritical

/-! Constructing the two required local branches of the rational function. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


omit [CharZero K] [CharZero E] in
lemma flip (φ : K[X] →+* E) (u v r : K) : pair φ u v r=pair φ v u r := by
  rw [pair,pair,mul_comm (gap φ u)]

variable (t : LineField.Chart φ D Z δ)
include t

lemma ends (g : Fixed δ a b h u v r s) :
    IsoResidue.Branch (place t 1).S (place t 1).u (base φ a b) (field φ u v r s) D Z ∧
    IsoResidue.Branch (place t (-1)).S (place t (-1)).u (base φ a b)
      (field φ u v r s) D Z := by
  obtain ⟨y,z⟩:=readings t g
  constructor
  · refine critical t g.base1 t.dz.one one_ne_zero ?_ y
    rw [field,add_comm]
    exact at_simple t (by norm_num) one_ne_zero g.altitude (at_pair t g.left.symm g.left'.symm _)
  refine critical t g.base2 (by rw [t.dz.neg,t.dz.one,neg_zero]) (by norm_num) ?_ z
  rw [field,add_comm,flip φ 1 (-1)]
  exact at_simple t (by norm_num) (by norm_num) g.altitude (at_pair t g.right.symm g.right'.symm _)
end
end Three.IsoCover
