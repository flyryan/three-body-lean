import IsoConicFinal

/-! Scaled time and the first velocity comparison. -/
namespace Three.IsoTransport
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E L : Type*} [Field E] [Field L] [CharZero L] {ρ : E →+* L} {D Z : E → E}
  {F : L → L} {z p q X h : L} {A H : E}


def scaled (F : L → L) (z q a : L) := fun x => z*a/(2*q)*F x

lemma split (f : Law F) (coeff : ∀ x, scaled F z q (ρ (D A)) (ρ x)
    = ρ (IsoResidue.along D Z A x) + p/q*ρ (D x))
    (image : ρ H=p*q) (m : q≠0) :
    ρ (IsoResidue.along D Z A H) + p/q*ρ (D H)
      = z*ρ (D A)*(F p+(p/q)*F q)/2 := by
  rw [←coeff,image,scaled,prodD f]
  field_simp

lemma homogeneous (hom : ρ (Z H)=h-p*q) (physical : z*(F p + ρ A * F q)=2*(h-p*q)) :
    ρ (IsoResidue.along D Z A H) + ρ A*ρ (D H)
      = z*ρ (D A)*(F p+ρ A*F q)/2 := by
  rw [IsoResidue.along,map_sub,map_mul,map_mul,hom,sub_add_cancel]
  field_simp
  linear_combination -ρ (D A)*physical

end
end Three.IsoTransport
