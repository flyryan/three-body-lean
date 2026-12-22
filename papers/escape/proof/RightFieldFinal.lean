import RightFieldSpan

/-! The two parameter fields coincide, including all the time constants. -/
namespace Three.RightField
noncomputable section
open Three RatioLocal Polynomial LineChart LinePolynomial
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


open ZPlane LineValue

lemma rational_field [CharZero E] (G : Clock D s) :
    ∃ j : FieldOf (LineFlex.constants G.law) →+* E,
      Param (LineFlex.constants G.law).subtype s j := by
  have f (u:LineFlex.constants G.law):logD D s⁻¹ ((LineFlex.constants G.law).subtype u)=0:=by
    unfold logD
    exact mul_eq_zero_of_right _ u.property
  have d:logD D s⁻¹ s=1:=by rw [logD,G.moves,inv_mul_cancel₀ G.nz]
  exact LinePlaces.variable_map (logD_law G.law _) d f

variable {H F : E → E} {Y : Clock F y}

lemma constant (p : RightSheet.Chart G H t z) (q : RightSheet.Chart Y H t w)
    (b : LineFlex.constants G.law) :
    ∃ c : LineFlex.constants Y.law, (LineFlex.constants Y.law).subtype c=
      (LineFlex.constants G.law).subtype b := by
  have r : D (b:E)=0:=b.property
  rw [p.shift] at r
  have a:= (mul_eq_zero.mp r).resolve_left p.unit
  exact ⟨⟨b,by change F b=0;rw [q.shift,a,mul_zero]⟩,rfl⟩

theorem transfer [CharZero E] (p : RightSheet.Chart G H t z)
    (q : RightSheet.Chart Y H t (-z))
    {j : FieldOf (LineFlex.constants G.law) →+* E}
    (m : Param (LineFlex.constants G.law).subtype s j)
    {C : SpaceRows.Row E} (a : RightFit.Fit Y t C (RightMinus.negative E))
    (b : SpaceRows.System C H r w x) : IsAlgebraic j.fieldRange r := by
  obtain ⟨l,i⟩:=rational_field Y
  have e:y*s= -1:=by rw [q.param,←sub_eq_add_neg];exact p.joint
  have h:l.fieldRange=j.fieldRange:=le_antisymm
    (two i m e (constant q p)) (two m i (by rw [mul_comm,e]) (constant p q))
  rw [←h]
  exact SpaceLift.over (RightRadial.algebraic a q.first b i)

end
end Three.RightField
