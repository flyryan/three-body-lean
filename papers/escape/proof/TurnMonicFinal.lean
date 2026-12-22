import TurnMonicAngle

/-! All non-energy factors separate and have bounded specializations. -/
namespace Three.TurnMonic
noncomputable section
open TurnField TurnProject LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] {ψ : K[X] →+* E}
  {D Z : E → E} {d : K → K} {p q : K[X]} {a : K} {x A : E}


variable (w : Swap ψ D Z d) (c : ∀ z,D (Z z)=Z (D z))
include w c

omit c in
theorem tilted (j : Prime p) (m : p.Monic) (n : a≠0)
    (h : Multiple (atPrime ψ j) (ψ p) (IsoResidue.along D Z (ψ (C a)) (ψ p))) :
    Normal ψ D Z (ψ (C a)) p := by
  rw [lifted w] at h
  have e:=Locus.contract w.inj j _ h
  refine ⟨?_,fun i v => ⟨_,coefficient w n m e i v⟩⟩
  have pn:=(map_ne_zero_iff _ w.inj).mpr m.ne_zero
  refine ⟨0,w.angle.zero,?_⟩
  rw [ratio,lifted w,law w.coeff m e,map_mul,mul_div_cancel_right₀ _ pn,
    map_mul,map_mul,map_natCast,map_natCast,prodD w.scale,LineField.number w.scale,
    w.fixed,zero_mul,mul_zero,add_zero,mul_zero]

theorem choice (j : Prime p) (m : p.Monic) (n : a≠0)
    (h : TurnPrime.Admissible ψ D (IsoResidue.along D Z (ψ (C a))) q j) :
    p ∣ q ∨ Normal ψ D Z (ψ (C a)) p := by
  rcases h with e|e|e
  · exact .inl e
  · exact .inr (angular w c j m e)
  · exact .inr (tilted w j m n e)

end
end Three.TurnMonic
