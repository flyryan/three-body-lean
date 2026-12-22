import SpaceLiftRestrict

/-! Reduction to one common finite extension and place over zero. -/
namespace Three.SpaceLift
noncomputable section
open Three RatioLocal SpaceRows Polynomial LineValue SpaceMap
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {F : Type} [Field F] {P : LineValue.Point K F}
  {i₀ : F →+* E} {a₀ b₀ : K} {C : SpaceRows.Row E}


open ZPlane

lemma closed [CharZero E] [IsAlgClosed E] (a : Local)
    (q : SpaceRows.Chart G C) (h : SpaceRows.System C D r w x) : False := by
  have f (u:LineFlex.constants G.law):logD D s⁻¹ ((LineFlex.constants G.law).subtype u)=0:=by
    unfold logD
    exact mul_eq_zero_of_right _ u.property
  have d:logD D s⁻¹ s=1:=by rw [logD,G.moves,inv_mul_cancel₀ G.nz]
  obtain ⟨_,m⟩:=LinePlaces.variable_map (logD_law G.law _) d f
  exact in_field m a q h

theorem reduce [CharZero E] (a : Local)
    (q : SpaceRows.Chart G C) (h : SpaceRows.System C D r w x) : False := by
  apply SpaceMap.reduction q h
  intro S _ _ _ F z y b c R g u m
  exact closed a u m

end
end Three.SpaceLift
