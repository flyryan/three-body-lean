import SpaceFixedPositive

/-! An unchanging shape has a constant force matrix. -/
namespace Three.SpaceFixed
noncomputable section
open Three RatioMotion RatioForces RatioLocal SpaceSpeeds
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


lemma fixed (p : Parameters D k u v L) (l : Law D)
    (t : s^2+2*L*c=1+L^2) (z : s≠0) (i : D c=0) :
    D (aa k u v s)=0 ∧ D (bb v L s)=0 ∧
    D (ee u L s)=0 ∧ D (dd k u v L s)=0 := by
  have g : D 2=0:=by rw [show (2:E)=1+1 by norm_num,l.add,l.one,add_zero]
  have w:=congrArg D t
  simp only [l.add,pow_two,prodD l,g,l.one,p.ratio,i] at w
  have j : D s=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' E) z)
    linear_combination w
  let R:= LineFlex.constants l
  have x : k∈R:=p.common
  have y : u∈R:=p.first
  have w : v∈R:=p.second
  have a : L∈R:=p.ratio
  have b : s∈R:=j
  exact ⟨R.sub_mem (R.neg_mem (R.add_mem x y)) (R.div_mem w (R.pow_mem b 3)),
    R.sub_mem (R.div_mem (R.mul_mem w a) (R.pow_mem b 3)) (R.div_mem w (R.pow_mem a 2)),
    R.sub_mem (R.div_mem (R.div_mem y a) (R.pow_mem b 3)) (R.div_mem y a),
    R.sub_mem (R.div_mem (R.neg_mem (R.add_mem x w)) (R.pow_mem a 3)) (R.div_mem y (R.pow_mem b 3))⟩

end
end Three.SpaceFixed
