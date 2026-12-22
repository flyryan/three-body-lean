import IsoFlexAvailable

/-! A changing reduced motion in an algebraically closed field admits velocity variation. -/
namespace Three.IsoFlex
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ} {F W : E → E}
  {x y u v R α γ I k j : E}


theorem closed [IsAlgClosed E] (m : Motion c e F x y u v R α γ)
    (w : area x y u v≠0) : LineFlex.Flex F x y u v := by
  let K:=LineFlex.constants m.law
  let ι:=K.subtype
  have : IsAlgClosed K:=LineGaps.closed m.law
  obtain ⟨a,b,d,h,r,s,bd,g,bg,hh,rr,ss,nr,ns⟩ :=
    available (ι:=ι) m (fun z h => ⟨⟨z,h⟩,rfl⟩)
  have fix : ∀ t,F (ι t)=0 := fun t=>t.property
  obtain ⟨T,B,J,_⟩:=coordinates m w g bg (fix b) (fix d) (fix a)
  obtain ⟨i,ρ,j⟩:=J.exists_pair
  have exc:=IsoCoefficient.exclude j fix m w B bd (fix a) hh rr ss nr ns
  obtain ⟨W,l,H,e₀⟩:=LineKinetic.vary exc
  have f : ∀ t, F t=0 → W t=0 := by
    intro t h₀
    let u : K:=⟨t,h₀⟩
    change W (ι u)=0
    rw [←j.lower,←j.upper,H]
  have z : W (down (ι a) x y)=0 := by rw [←j.origin,←j.upper,H]
  have X : W (up (ι a) x y)=0 := by
    rw [B.upper,prodD l,z,zero_mul,zero_add,←IsoCoefficient.read j b d,H,mul_zero]
  obtain ⟨xx,yy⟩ := positions l (f _ (fix a)) g.ne X z
  exact ⟨W,l,f,xx,yy,velocities l (f _ (fix a)) (speeds g.sq (IsoNull.velocity m w)).2 e₀⟩

end
end Three.IsoFlex
