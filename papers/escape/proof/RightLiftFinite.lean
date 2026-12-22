import RightLiftClock

/-! Lower the positive system, solve its two linear equations and use the rate obstruction. -/
namespace Three.RightLift
noncomputable section
open Three RatioLocal LineValue SpaceRows SpaceMap RightNear RightFit SpaceLift RightMass
variable {E F K : Type} [Field E] [Field F] [Field K] {P : LineValue.Point K F}
  {s x y r w a b c d e k h p q t z : E} {D H : E → E} {G : Clock D s} {X : Row E}
  {f g u v : F} {Y : Row F} {A B α β : K} {ι : F →+* E} {L : F → F}


lemma finite [CharZero E] [CharZero F] [CharZero K] (j : Link G P ι)
    (m : RightSheet.Chart G H t z) (l : LineTame.Data P L f) (c₀ : ∀ y,ι (L y)=D (ι y))
    (c₁ : D a=0) (c₂ : D h=0) (g₁ : Allowed a h)
    (o : Fit G (t^2) X (RightPlus.positive a h))
    (b₁ : SpaceRows.System X H (ι u) w x) : False := by
  obtain ⟨U,b,k₀,h₀,u₀⟩:=RightLift.change j m l c₀
  obtain ⟨A,y₁⟩:=j.constants a c₁
  obtain ⟨B,y₂⟩:=j.constants h c₂
  rw [←y₁,←y₂] at g₁ o
  rw [RightMass.mapping,RightMass.mapping] at g₁
  rw [←k₀] at o
  obtain ⟨Y,e₁,r₀⟩:=RightGerm.join_rows j o
  rw [←e₁] at b₁
  obtain ⟨w,x,v₀⟩:=RightPivot.descend h₀ r₀ g₁ u₀ b₁
  exact RightEigen.impossible h₀ r₀ g₁ v₀

end
end Three.RightLift
