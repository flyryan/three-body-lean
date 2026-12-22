import RightEigenFinal

/-! Change the local derivation to differentiation in the leg ratio. -/
namespace Three.RightLift
noncomputable section
open Three RatioLocal LineValue SpaceRows SpaceMap RightNear RightFit SpaceLift RightMass
variable {E F K : Type} [Field E] [Field F] [Field K] {P : LineValue.Point K F}
  {s x y r w a b c d e k h p q t z : E} {D H : E → E} {G : Clock D s} {X : Row E}
  {f g u v : F} {Y : Row F} {A B α β : K} {ι : F →+* E} {L : F → F}


lemma change [CharZero E] [CharZero F] [CharZero K] (j : Link G P ι) (m : RightSheet.Chart G H t z)
    (l : LineTame.Data P L f) (c₀ : ∀ y,ι (L y)=D (ι y)) :
    ∃ (U : F → F) (b : F), ι b=t ∧ LineTame.Data P U b ∧ ∀ y,ι (U y)=H (ι y) := by
  obtain ⟨b,e,w⟩:=j.read (a₀:=0) (x:=t) (by simpa only [map_zero] using m.basic.1)
  obtain ⟨ξ,y,q₀⟩:=m.adjust
  obtain ⟨u,a₁,z₀⟩:=j.read (a₀:=1) (x:=ξ) (by simpa only [map_one] using y)
  have p₀ (v:F) : ι (logD L u v)=H (ι v):=by rw [logD,map_mul,c₀,a₁,q₀]
  refine ⟨_,b,e,⟨logD_law l.law u,w,?_,?_,?_,l.full,0,?_⟩,p₀⟩
  · apply (map_ne_zero ι).mp
    rw [e]
    exact m.log.nz
  · apply ι.injective
    rw [p₀,e,m.log.moves]
  · intro k
    rw [logD,l.fixed,mul_zero]
  intro x h
  rw [pow_zero,one_mul,logD]
  exact P.S.mul_mem z₀.reg (l.stable x h)

end
end Three.RightLift
