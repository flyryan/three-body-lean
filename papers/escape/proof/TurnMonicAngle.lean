import TurnMonicInvariant

/-! Factors fixed by the angular derivation. -/
namespace Three.TurnMonic
noncomputable section
open TurnField TurnProject LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] {ψ : K[X] →+* E}
  {D Z : E → E} {d : K → K} {p q : K[X]} {a : K} {x A : E}


variable (w : Swap ψ D Z d) (c : ∀ z,D (Z z)=Z (D z))

theorem zero_split (ld : Law D) (lz : Law Z) (c : ∀ z,D (Z z)=Z (D z))
    (za : Z A=0) (n : x≠0) (h : D x=0) : Separated D Z A x := by
  have l : D (ratio Z x)=0 := by
    rw [ratio,IsoRatio.quotient ld n,c,h,lz.zero,zero_div,mul_zero,zero_div,sub_zero]
  refine ⟨Z (ratio Z x),by rw [c,l,lz.zero],?_⟩
  have u : ratio (IsoResidue.along D Z A) x=D A * ratio Z x := by
    rw [ratio,ratio,IsoResidue.along,h,mul_zero,sub_zero,mul_div_assoc]
  rw [u,prodD lz,←c,za,ld.zero,zero_mul,zero_add]

include w c
theorem angular (j : Prime p) (m : p.Monic)
    (h : Multiple (atPrime ψ j) (ψ p) (D (ψ p))) :
    Normal ψ D Z (ψ (C a)) p := by
  rw [w.by_coefficient] at h
  have b:=fixed w.coeff m (Locus.contract w.inj j _ h)
  have e : D (ψ p)=0 := by rw [w.by_coefficient,b,map_zero]
  refine ⟨zero_split w.angle w.scale c (w.fixed a) ((map_ne_zero_iff _ w.inj).mpr m.ne_zero) e,?_⟩
  intro i _
  have v:=congrArg (fun q:K[X]=> q.coeff i) b
  simp only [byCoeff_at,coeff_zero] at v
  exact ⟨0,by rw [pow_zero,mul_one,w.varies,v,map_zero,map_zero]⟩

end
end Three.TurnMonic
