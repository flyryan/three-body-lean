import TurnRootLocal

/-! The readings of an affine factor are zero or one at the selected places. -/
namespace Three.TurnRoot
noncomputable section
open TurnField TurnProject IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E} {S : Subring E}
  {φ : K[X] →+* E} {a b : K} {x y u G w z : E}


theorem fraction_zero (n : x≠0) (j : Value P (w*x⁻¹) 0) :
    Value P (w/(w-x)) 0 := by
  have g:=j.div (j.sub P.one) (by simp)
  rw [zero_div,show w*x⁻¹-1=(w-x)*x⁻¹ by rw [sub_mul,mul_inv_cancel₀ n],
    mul_div_mul_right _ _ (inv_ne_zero n)] at g
  exact g

theorem pole (i : x∉P.S) (r : w∈P.S) :
    Value P (w/(w-x)) 0 := by
  apply fraction_zero (x:=x) (fun h=>i (h.symm ▸ P.S.zero_mem))
  rw [mul_comm]
  exact Value.small.mpr ((inverse_small P.loc i).times r)

theorem absent (n : w≠0) (v : w⁻¹∈P.S) (j : Value P x 0) :
    Value P (w/(w-x)) 1 := by
  have q : Value P (x*w⁻¹) 0:=Value.small.mpr ((Value.small.mp j).times v)
  have e:=(P.one.sub q).inv (by simp)
  rw [sub_zero,inv_one,show 1-x*w⁻¹=(w-x)*w⁻¹ by rw [sub_mul,mul_inv_cancel₀ n],
    mul_inv_rev,inv_inv,←div_eq_mul_inv] at e
  exact e

theorem base (n : x≠0) (p : x*y≠0) (l : (x*y)⁻¹∈P.S) (k : x+y∈P.S) (r : x*y∈P.S)
    (j : Value P w 0) : Value P (w/(w-x)) 0 := by
  have b:y∈P.S:=by
    by_contra h
    exact transfers P.loc (by rwa [mul_comm] : y*x∈P.S) h (by rwa [add_comm])
  have d:=P.S.mul_mem b l
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ (right_ne_zero_of_mul p),one_mul] at d
  exact fraction_zero n (Value.small.mpr ((Value.small.mp j).times d))

end
end Three.TurnRoot
