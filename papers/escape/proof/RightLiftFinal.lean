import RightLiftFinite

/-! Specialize at the place over the positive zero of the conic parameter. -/
namespace Three.RightLift
noncomputable section
open Three RatioLocal LineValue SpaceRows SpaceMap RightNear RightFit SpaceLift RightMass
variable {E F K : Type} [Field E] [Field F] [Field K] {P : LineValue.Point K F}
  {s x y r w a b c d e k h p q t z : E} {D H : E → E} {G : Clock D s} {X : Row E}
  {f g u v : F} {Y : Row F} {A B α β : K} {ι : F →+* E} {L : F → F}


open ZPlane LineAdjoin LinePolynomial LineChart

theorem in_field [CharZero E] [IsAlgClosed E]
    {j : FieldOf (LineFlex.constants G.law) →+* E}
    (m : Param (LineFlex.constants G.law).subtype s j) (a₁ : IsAlgebraic j.fieldRange r)
    (m₁ : RightSheet.Chart G H t z) (c₁ : D a=0) (c₂ : D h=0)
    (g₁ : Allowed a h) (o : Fit G (t^2) X (RightPlus.positive a h))
    (b₁ : SpaceRows.System X H r w x) : False := by
  let B:=LineFlex.constants G.law
  have : IsAlgClosed B:=LineGaps.closed G.law
  let L:=logD D s⁻¹
  have l:Law L:=logD_law G.law _
  have d:L s=1:=by rw [show L s=s⁻¹*D s by rfl,G.moves,inv_mul_cancel₀ G.nz]
  have f (u:B):L (B.subtype u)=0:=by
    change s⁻¹*D (B.subtype u)=0
    rw [show D (B.subtype u)=0 from u.property,mul_zero]
  obtain ⟨S,small,_,b⟩:=LineAdjoin.split a₁
  obtain ⟨U,u,du,j₀,c⟩:=LineAdjoin.restrict S m l d f
  obtain ⟨P,p,y⟩:=LinePlaces.origin (parameter S) (base S).finite u du j₀
  let z:=localMap S (coordinate B)
  have g:Link G P (embedding S):=by
    refine ⟨?_,z,coordinate_eq S m,y.vanish⟩
    intro a h
    refine ⟨⟨a,h⟩,?_⟩
    rw [p]
    exact constant_eq S m _
  have v (t:S):embedding S (logD U z t)=D (embedding S t):=by
    unfold logD
    rw [map_mul,←c]
    change embedding S (localMap S (coordinate B))*(s⁻¹*D (embedding S t))=_
    rw [coordinate_eq S m,mul_inv_cancel_left₀ G.nz]
  exact RightLift.finite (u:=(⟨r,b⟩:S)) g m₁ y v c₁ c₂ g₁ o b₁

end
end Three.RightLift
