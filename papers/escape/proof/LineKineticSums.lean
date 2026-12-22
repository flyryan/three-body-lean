import LineKineticImage

/-! The evaluated rational potential has exactly the two required derivatives -/
namespace Three.LineKinetic
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal Polynomial
variable {K E L : Type*} [Field K] [Field E] [Field L] {j : ℂ →+* L} {x z p q : L} {F : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {φ : K[X] →+* E} {ι : ℂ →+* K} {ρ : E →+* L} {β : K} {D Z : E → E} {δ : K → K}


def H (φ : K[X] →+* E) (ι : ℂ →+* K) (β : K) (b : ℂ) (A B R : Ray ℂ) :=
  LineTriple.force φ β (ι b) (LineNormals.lift ι A) (LineNormals.lift ι B)
    (LineNormals.lift ι R)

variable (m : Images j x z φ ι β ρ) (l : Laws j x z p q F b A B R)
include m l

lemma image_energy : ρ (H φ ι β b A B R) = p*q := by
  rw [H,LineTriple.force,map_add,map_add,map_add,m.constant,m.value,m.value,m.value,l.energy]

variable [CharZero L] (d : LineField.Chart φ D Z δ)
  (g : LineTriple.Good δ β (ι b) (LineNormals.lift ι A) (LineNormals.lift ι B)
    (LineNormals.lift ι R))
include d g

lemma image_first : ρ (D (H φ ι β b A B R)) = F q / 2 := by
  have v : (2:L) ≠ 0 := by norm_num
  rw [H,LineTriple.force,d.dx.add,d.dx.add,d.dx.add,(d.value _).1,map_add,map_add,map_add,
    map_zero,zero_add,(m.partial d g.dz g.left).1,(m.partial d g.dz g.mid).1,
    (m.partial d g.dz g.right).1,l.qdot,mul_div_cancel_left₀ _ v]

lemma image_second : ρ (Z (H φ ι β b A B R)) = F p / 2 := by
  have v : (2:L) ≠ 0 := by norm_num
  rw [H,LineTriple.force,d.dy.add,d.dy.add,d.dy.add,(d.value _).2,g.db,map_zero,map_zero,
    map_add,map_add,map_add,map_zero,zero_add,(m.partial d g.dz g.left).2,(m.partial d g.dz g.mid).2,
    (m.partial d g.dz g.right).2,l.pdot,mul_div_cancel_left₀ _ v]

end
end Three.LineKinetic
