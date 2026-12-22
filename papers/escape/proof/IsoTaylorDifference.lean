import IsoTaylorFirst

/-! Coefficient change read from a bounded trial error. -/
namespace Three.IsoTaylor
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}


variable [CharZero K] [CharZero E] {n : ℕ}

theorem difference (u : Data P H z) (a : Values P m q)
    (b : Value P L l) (f : Value P T l)
    (v : Value P ((L-T)/z^n) X) :
    Value P ((m.op H L-m.op H T)/z^n) (q.indicial l n*X) := by
  let W := L-T
  have j : m.op H L-m.op H T=L*quad m H W + W*quad m H T+m.d*H W+m.e*W := by
    unfold W Row.op quad
    rw [u.law.sub,u.law.sub]
    ring
  have h := u.quiet.small _ f.reg
  have g := ((a.a.mul (u.quiet.small _ h.reg)).add (a.b.mul h)).add (a.c.mul f)
  have k := ((a.a.mul (second u v)).add (a.b.mul (shift u v))).add (a.c.mul v)
  have y := (((b.mul k).add (v.mul g)).add (a.d.mul (shift u v))).add (a.e.mul v)
  rw [j]
  convert y using 1
  · unfold quad W
    ring
  unfold Row.indicial
  ring

def approx (P : LineValue.Point K E) (l X : K) (z : E) := P.i l + P.i X*z

omit [CharZero K] [CharZero E] in
theorem trial (v : Value P z 0) (l X : K) : Value P (approx P l X z) l := by
  simpa only [approx,mul_zero,add_zero] using (P.const l).add ((P.const X).mul v)

omit [CharZero K] [CharZero E] in
lemma term (u : Data P H z) (X : K) : H (P.i X*z) = P.i X*z := by
  rw [prodD u.law,u.fixed,u.hz,zero_mul,zero_add]

omit [CharZero K] [CharZero E] in
theorem trial_exact (u : Data P H z) (q : Row K) (l X : K) :
    (lift P q).op H (approx P l X z) =
    P.i (q.leading l) + z*P.i (q.indicial l 1 * X) + z^2*P.i (q.pole 1 * X^2) := by
  rw [expand P q l u.law (u.fixed l),approx,add_sub_cancel_left,lin,quad,term u,term u]
  simp only [Row.indicial,Row.pole,lift,map_mul,map_add,map_one,map_ofNat,map_pow]
  ring
end
end Three.IsoTaylor
