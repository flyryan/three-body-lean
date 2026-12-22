import IsoTransportChanges

/-! Recover the two forces by subtracting the radial derivative. -/
namespace Three.IsoTransport
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E L : Type*} [Field E] [Field L] [CharZero L] {ρ : E →+* L} {D Z : E → E}
  {F : L → L} {z p q X h : L} {A H : E}


theorem forces (f : Law F) (coeff : ∀ x, scaled F z q (ρ (D A)) (ρ x)
    = ρ (IsoResidue.along D Z A x)+p/q*ρ (D x))
    (image : ρ H=p*q) (m : q≠0) (off : p/q ≠ ρ A)
    (hom : ρ (Z H)=h-p*q) (physical : z*(F p + ρ A * F q)=2*(h-p*q)) :
    ρ (D H) = z*ρ (D A)*F q/2 ∧ ρ (IsoResidue.along D Z A H) = z*ρ (D A)*F p/2 := by
  have a:=split f coeff image m
  have b:=homogeneous (D:=D) hom physical
  have t : ρ (D H) = z*ρ (D A)*F q/2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr off)
    linear_combination a-b
  refine ⟨t,?_⟩
  linear_combination b - ρ A*t

theorem transport (f : Law F) (coeff : ∀ x, scaled F z q (ρ (D A)) (ρ x)
    = ρ (IsoResidue.along D Z A x)+p/q*ρ (D x))
    (image : ρ H=p*q) (n : p≠0) (m : q≠0) (off : p/q ≠ ρ A)
    (hom : ρ (Z H)=h-p*q) (physical : z*(F p + ρ A * F q)=2*(h-p*q)) :
    LineMinimal.Transport ρ D (IsoResidue.along D Z A) (scaled F z q (ρ (D A))) (p/q) H := by
  obtain ⟨u,v⟩:=forces f coeff image m off hom physical
  refine ⟨f.scale _,coeff,?_⟩
  rw [scaled,quotient f m,ratio,ratio,map_div₀,map_div₀,image,u,v]
  field_simp

end
end Three.IsoTransport
