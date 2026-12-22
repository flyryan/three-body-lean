import PlaceUnit

/-! A rational parameter for the two positive lengths of a mirror configuration. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E}
  {U V' X Y : V E} {r s a b : E}


/-- Here r is the base, s twice the common arm and X twice the signed altitude. -/
structure Wing (r s : E) (X : V E) : Prop where
  base : r≠0
  sum : r+s≠0
  eqn : s*s=r*r+X ⋆₃ X

lemma Wing.dot (w : Wing r s X) :
    (r+s)*(normed X (r+s) ⋆₃ normed X (r+s))=s-r := by
  have u := unnorm X w.sum
  have v := congrArg (fun x => x ⋆₃ x) u
  simp only [mul_dot,dot_mul] at v
  apply mul_left_cancel₀ w.sum
  rw [v]
  linear_combination -w.eqn

lemma Wing.den [CharZero E] (w : Wing r s X) :
    1-(normed X (r+s) ⋆₃ normed X (r+s))≠0 := by
  intro e
  have l := w.dot
  rw [←sub_eq_zero.mp e,mul_one] at l
  apply mul_ne_zero two_ne_zero w.base
  linear_combination l

lemma Wing.rebuild [CharZero E] (w : Wing r s X) :
    s=r*(1+(normed X (r+s) ⋆₃ normed X (r+s)))/
      (1-(normed X (r+s) ⋆₃ normed X (r+s))) := by
  rw [eq_div_iff w.den]
  linear_combination -w.dot

lemma Wing.newArm [CharZero E] {L : Type} [Field L] [CharZero L] {g : ℝ →+* L}
    {b d : L} {H : V L} {k : Link c g} (w : Wing r s X) (l : Wing b d H)
    (e : k.rel r b) (y : k.vec (normed X (r+s)) (normed H (b+d))) : k.rel s d := by
  have p := k.dot y y
  rw [w.rebuild,l.rebuild]
  exact k.div (k.times e (k.plus k.one p)) (k.sub k.one p) l.den

end
end Three.Place
