import ShapeChartTable

/-! Adjoin the radial slope and coefficient supports before taking a single place. -/
namespace Three.ShapeChart
noncomputable section
open Three RatioLocal SpacePlace SpaceRows SpaceJet ShapeRoot
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E} {α τ : Base V}


open LineValue SpaceMap SpaceLift ZPlane LineAdjoin LinePolynomial LineChart
lemma in_field [CharZero E] [IsAlgClosed E]
    {j : FieldOf (LineFlex.constants G.law) →+* E}
    (m : Param (LineFlex.constants G.law).subtype s j) (a₁ : SpaceLift.Local)
    (q : Data G C) (h : SpaceRows.System C D r w x) : False := by
  let B:=LineFlex.constants G.law
  have : IsAlgClosed B:=LineGaps.closed G.law
  let L:=logD D s⁻¹
  have l:Law L:=logD_law G.law _
  have d:L s=1:=by rw [show L s=s⁻¹*D s by rfl,G.moves,inv_mul_cancel₀ G.nz]
  have f (u:B):L (B.subtype u)=0:=by
    change s⁻¹*D (B.subtype u)=0
    rw [show D (B.subtype u)=0 from u.property,mul_zero]
  obtain ⟨S,small,later⟩:=((specialise m q).and (ShapeField.Later.elem
      (SpaceLift.over (algebraic q h m))))
  obtain ⟨rows,b⟩:=later S le_rfl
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
  obtain ⟨R,b₀,z₀⟩:=rows P g y.full
  apply a₁ (y:=(⟨r,b⟩:S)) (w:=w) (x:=x) y z₀ v
  rw [b₀]
  exact h

lemma closed [CharZero E] [IsAlgClosed E] (a : SpaceLift.Local)
    (q : Data G C) (h : SpaceRows.System C D r w x) : False := by
  have f (u:LineFlex.constants G.law):logD D s⁻¹ ((LineFlex.constants G.law).subtype u)=0:=by
    unfold logD
    exact mul_eq_zero_of_right _ u.property
  have d:logD D s⁻¹ s=1:=by rw [logD,G.moves,inv_mul_cancel₀ G.nz]
  obtain ⟨_,m⟩:=LinePlaces.variable_map (logD_law G.law _) d f
  exact in_field m a q h


end
end Three.ShapeChart
