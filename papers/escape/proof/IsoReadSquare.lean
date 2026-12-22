import IsoReadExtract

/-! Integer order two, including when the error starts at fractional order. -/
namespace Three.IsoRead
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall IsoIndicial IsoTaylor
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}
  {n i : ℕ} {c A B : K}


variable [CharZero K] [CharZero E]

theorem square (u : Data P H z) (a : Values P t h) (b : Value P L l)
    (e : Eqn P H z L q p t) (v : Value P ((L-P.i l)/z) X) :
    LineWall.Silent P H
      (P.i (q.indicial l 2)*L/z^2-P.i (-(q.pole 1*X^2+p.leading l))) := by
  have w := (at_stack q p u.vanish a).root u.quiet b e
  have y := quadratic q (n:=1) u (by rwa [pow_one] : Value P ((L-P.i l)/z^1) X)
  rw [pow_one,Nat.cast_one] at y
  have k := (((v.mul y).add (evaluate (lift_at P p) u.quiet b)).add
    (u.vanish.mul (evaluate a u.quiet b))).neg
  rw [zero_mul,add_zero,mul_left_comm,←sq] at k
  have j : Value P ((lin P q l H (L-P.i l)+P.i 0*z^0)/z^2)
      (-(q.pole 1*X^2+p.leading l)) := by
    unfold Eqn at e
    rw [apply_stack,IsoTaylor.expand P q l u.law (u.fixed l),w,map_zero] at e
    convert k using 1
    rw [map_zero]
    field_simp [u.nz]
    linear_combination e
  simpa only [Nat.cast_ofNat] using eliminate u (by decide : 0<2) j

end
end Three.IsoRead
