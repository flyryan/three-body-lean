import ApsisEnergyFinal

/-! Invert the cross product on the plane normal to a nonzero angular vector. -/
namespace Three.ApsisMove
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Place Hodograph
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E} {k R : E}
  {N U A H B n v : V E} {l : Place.Link c c}


def solve (H A : V E) := (H ⋆₃ H)⁻¹ • (H ×₃ A)

lemma plane (H A : V E) : H ⋆₃ solve H A=0 := by
  rw [solve,dot_mul,dot_comm H (H ×₃ A),cross_dot_l,mul_zero]

lemma right (h : H ⋆₃ H≠0) (t : H ⋆₃ A=0) :
    (solve H A) ×₃ H=A := by
  rw [solve,scaled_cross,cross_double,t,zero_smul,sub_zero,inv_smul_smul₀ h]

lemma left (h : H ⋆₃ H≠0) (t : H ⋆₃ v=0) :
    solve H (v ×₃ H)=v := by
  rw [solve,double_cross,t,zero_smul,sub_zero,inv_smul_smul₀ h]

lemma derivative (d : Law D) (h : H ⋆₃ H≠0) (j : D ∘ H=0) (z : D ∘ A=0) :
    D ∘ solve H A=0 := by
  rw [solve,dif_smul d,LineResidue.inv d h,dif_dot d,dif_cross d,j,z,zero_dot,dot_zero,
    zero_add,neg_zero,zero_mul,zero_smul,zero_cross,cross_zero,zero_add,zero_add,smul_zero]

lemma mapped (h : H ⋆₃ H≠0) (j : l.vec H H) (t : l.vec A B) :
    l.vec (solve H A) (solve H B) :=
  l.scale (l.inverse (l.dot j j) h) (link_cross j t)

end
end Three.ApsisMove
