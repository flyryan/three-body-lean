import SpaceLiftTable

/-! On a finite differential extension containing the radial slope, specialize at zero. -/
namespace Three.SpaceLift
noncomputable section
open Three RatioLocal SpaceRows Polynomial LineValue SpaceMap
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {F : Type} [Field F] {P : LineValue.Point K F}
  {i₀ : F →+* E} {a₀ b₀ : K} {C : SpaceRows.Row E}


open ZPlane LineAdjoin LinePolynomial LineChart

lemma over {i : K →+* E} (h : AlgebraicOver i r) : IsAlgebraic i.fieldRange r := by
  obtain ⟨p,n,e⟩:=h
  refine ⟨p.map i.rangeRestrictField,Polynomial.map_ne_zero n,?_⟩
  rw [aeval_def,eval₂_map]
  exact e

/-- Only the radial unknown has been put in the finite extension at this point. -/
def Local : Prop :=
  ∀ {E F K : Type} [Field E] [Field F] [Field K] [CharZero F] [CharZero K]
    {P : LineValue.Point K F} {z y : F} {H : F → F} {R : SpaceRows.Row F}
    {i : F →+* E} {w x : E} {D : E → E},
    LineTame.Data P H z → Table P R → (∀ t,i (H t)=D (i t)) →
    SpaceRows.System (transport i R) D (i y) w x → False

lemma in_field [CharZero E] [IsAlgClosed E]
    {j : FieldOf (LineFlex.constants G.law) →+* E}
    (m : Param (LineFlex.constants G.law).subtype s j) (a₁ : Local)
    (q : SpaceRows.Chart G C) (h : SpaceRows.System C D r w x) : False := by
  let B:=LineFlex.constants G.law
  have : IsAlgClosed B:=LineGaps.closed G.law
  let L:=logD D s⁻¹
  have l:Law L:=logD_law G.law _
  have d:L s=1:=by rw [show L s=s⁻¹*D s by rfl,G.moves,inv_mul_cancel₀ G.nz]
  have f (u:B):L (B.subtype u)=0:=by
    change s⁻¹*D (B.subtype u)=0
    rw [show D (B.subtype u)=0 from u.property,mul_zero]
  obtain ⟨S,small,_,b⟩:=LineAdjoin.split (over (SpaceSlope.algebraic q h m))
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
  obtain ⟨R,b₀,z₀⟩:=g.table q
  apply a₁ (y:=(⟨r,b⟩:S)) (w:=w) (x:=x) y z₀ v
  rw [b₀]
  exact h

end
end Three.SpaceLift
