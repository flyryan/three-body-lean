import IsoReadSquare

/-! Cubic coefficient from the regular quotient through order two. -/
namespace Three.IsoRead
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall IsoIndicial IsoTaylor
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}
  {n i : ℕ} {c A B : K}


lemma constant_shift (u : Data P H z) (s : q.pole 1=0) (l X : K) (L : E) :
    quad (lift P q) H (L-P.i l) = quad (lift P q) H (L-approx P l X z) := by
  have r : q.a+q.b+q.c=0 := by simpa only [Row.pole,one_pow,mul_one] using s
  have a := congrArg P.i r
  rw [map_add,map_add,map_zero] at a
  rw [approx,←sub_sub,IsoTaylor.quad,IsoTaylor.quad,u.law.sub _ (P.i X*z),term u,
    u.law.sub _ (P.i X*z),term u]
  simp only [lift]
  linear_combination P.i X*z*a

variable [CharZero K] [CharZero E]

theorem cube (u : Data P H z) (a : Values P t h) (b : Value P L l)
    (e : Eqn P H z L q p t) (s : q.pole 1=0)
    (v : Value P ((L-P.i l)/z) X)
    (y : Value P ((L-approx P l X z)/z^2) Y) :
    LineWall.Silent P H (P.i (q.indicial l 3)*L/z^3 -
      P.i (-(X*(q.pole 2*Y)+p.indicial l 1*X+h.leading l))) := by
  have w := (at_stack q p u.vanish a).root u.quiet b e
  have g := quadratic q u y
  rw [Nat.cast_ofNat,←constant_shift u s] at g
  have r := residual p u b (n:=1) (by rwa [pow_one] : Value P ((L-P.i l)/z^1) X)
  rw [pow_one,Nat.cast_one] at r
  have k := (((v.mul g).add r).add (evaluate a u.quiet b)).neg
  have j : Value P ((lin P q l H (L-P.i l)+P.i (p.leading l)*z^2)/z^3)
      (-(X*(q.pole 2*Y)+p.indicial l 1*X+h.leading l)) := by
    unfold Eqn at e
    rw [apply_stack,IsoTaylor.expand P q l u.law (u.fixed l),w,map_zero] at e
    convert k using 1
    field_simp [u.nz]
    linear_combination e
  simpa only [Nat.cast_ofNat] using eliminate u (by decide : 2<3) j

end
end Three.IsoRead
