import TurnDiffRing

/-! Division by units and logarithmic differentiation preserve the comparison. -/
namespace Three.TurnDiff
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W x' y' : E}


namespace Agree
omit [CharZero K] [CharZero E] in
lemma inv (f : Agree P W x x') (vx : Value P x a) (vx' : Value P x' c)
    (n : a≠0) (n' : c≠0) : Agree P W x⁻¹ x'⁻¹ := by
  have i:=vx.unit n
  have j:=vx'.unit n'
  refine ⟨i,j,?_⟩
  rw [show (x⁻¹-x'⁻¹)/W= -(x'⁻¹*(x⁻¹*((x-x')/W))) by
    have h:=vx.ne n
    have k:=vx'.ne n'
    rw [←mul_div_assoc,←mul_div_assoc,←neg_div]
    congr 1
    field_simp
    ring]
  exact P.S.neg_mem (P.S.mul_mem j (P.S.mul_mem i f.diff))

omit [CharZero K] [CharZero E] in
lemma div (f : Agree P W x x') (g : Agree P W y y')
    (vy : Value P y a) (vy' : Value P y' c) (n : a≠0) (n' : c≠0) :
    Agree P W (x/y) (x'/y') := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact f.mul (g.inv vy vy' n n')

theorem deriv (f : Agree P W x x') (u : Data P H z) (n : W≠0) :
    Agree P W (H x) (H x') := by
  refine ⟨(u.quiet.small _ f.left).reg,(u.quiet.small _ f.right).reg,?_⟩
  obtain ⟨i,s⟩:=u.full _ f.diff
  obtain ⟨q,t⟩:=u.value n
  have k : TurnLeading.Scale P H W (q:K):=⟨n,t⟩
  have a:=(k.read u s).dot.reg
  rw [u.law.sub] at a
  exact a

end Agree

end
end Three.TurnDiff
