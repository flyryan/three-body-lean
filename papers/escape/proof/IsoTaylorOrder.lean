import IsoTaylorStack

/-! Values after differentiation and division by an integer power of the parameter. -/
namespace Three.IsoTaylor
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}


variable [CharZero K] [CharZero E] {n : ℕ}

lemma shift (u : Data P H z) (v : Value P (W/z^n) X) :
    Value P (H W / z^n) ((n:K)*X) := by
  have b:= (u.quiet.small _ v.reg).add ((P.nat n).mul v)
  rw [u.site.fraction,zero_add,sub_div,mul_div_assoc,sub_add_cancel] at b
  exact b

lemma second (u : Data P H z) (v : Value P (W/z^n) X) :
    Value P (H (H W) / z^n) ((n:K)^2*X) := by
  rw [sq,mul_assoc]
  exact shift u (shift u v)

theorem quadratic (q : Row K) (u : Data P H z) (v : Value P (W/z^n) X) :
    Value P (quad (lift P q) H W / z^n) (q.pole n * X) := by
  have a := (lift_at P q)
  have b := ((a.a.mul (second u v)).add (a.b.mul (shift u v))).add (a.c.mul v)
  rw [quad,add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc]
  convert b using 1
  unfold Row.pole
  ring

theorem linear (q : Row K) (l : K) (u : Data P H z) (v : Value P (W/z^n) X) :
    Value P (lin P q l H W / z^n) (q.indicial l n * X) := by
  have b := (((P.const (q.a*l)).mul (second u v)).add
    ((P.const (q.b*l+q.d)).mul (shift u v))).add ((P.const (2*q.c*l+q.e)).mul v)
  rw [lin,add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc]
  convert b using 1
  unfold Row.indicial
  ring
end
end Three.IsoTaylor
