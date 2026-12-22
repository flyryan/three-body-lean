import TurnFlexSign

/-! An independent position pair forces an extra velocity direction. -/
namespace Three.TurnFlex
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F W : E → E} {x y u v d α β γ P Q I k j T : E}


theorem closed [IsAlgClosed E] (m : Orbit F x y u v d α β γ P Q)
    (na : α≠0) (nb : β≠0) (ng : γ≠0) (ns : γ-1≠0)
    (axis : P=0 ∨ Q=0) (active : P≠0 ∨ Q≠0)
    (w : area x y u v≠0)
    (dil : ∃ W, Law W ∧ (∀ z, F z=0 → W z=0) ∧ W x=x ∧ W y=y) :
    LineFlex.Flex F x y u v := by
  let K:=LineFlex.constants m.law
  let ι:=K.subtype
  have : IsAlgClosed K:=LineGaps.closed m.law
  have lift : ∀ z,F z=0 → ∃ t,ι t=z:=fun z h=>⟨⟨z,h⟩,rfl⟩
  have fix : ∀ t,F (ι t)=0 := fun t=>t.property
  obtain ⟨a,b,c,h,r,s,bc,g,bg,hh,rr,ss,nr,ne⟩ := available m lift na nb ng ns
  obtain ⟨σ,B,o,sg,n⟩:=signed_choice m lift axis active
  obtain ⟨T,A⟩ := IsoConic.cover g m.nx (TurnMotion.norm m w) m.nd (by rw [bg];exact m.dist)
  obtain ⟨W,l,H,p,q⟩:=dil
  have J:=IsoConic.free A m.law l fix H (fix b) (fix c) (fix a) m.left m.right p q w
  obtain ⟨i,ρ,j⟩:=J.exists_pair
  have sq : a^2= -1 := by apply ι.injective; rw [map_pow,map_neg,map_one,g.sq]
  have exc:=TurnLift.exclude j fix m w A o bc sq sg n nr ne rr ss hh
  obtain ⟨U,e,M,e₀⟩:=LineKinetic.vary exc
  have f : ∀ t, F t=0 → U t=0 := by
    intro t h₀
    obtain ⟨z,rfl⟩:=lift t h₀
    rw [←j.lower,←j.upper,M]
  have z : U (down (ι a) x y)=0 := by rw [←j.origin,←j.upper,M]
  have X : U (up (ι a) x y)=0 := by
    rw [A.upper,prodD e,z,zero_mul,zero_add,←IsoCoefficient.read j b c,M,mul_zero]
  obtain ⟨xx,yy⟩ := IsoFlex.positions e (f _ (fix a)) g.ne X z
  have bv : bar (ι a) u v≠0 := by
    intro b₀
    rw [b₀,div_zero,e.zero] at e₀
    exact zero_ne_one e₀
  exact ⟨U,e,f,xx,yy,IsoFlex.velocities e (f _ (fix a)) bv e₀⟩

end
end Three.TurnFlex
