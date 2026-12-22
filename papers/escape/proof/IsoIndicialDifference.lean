import IsoIndicialPole

/-! The logarithmic multiplier of the difference from a trial function. -/
namespace Three.IsoIndicial
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r : K} {H : E → E}
  {m : Row E} {q : Row K}


def multiplier (m : Row E) (H : E → E) (L T R : E) :=
  L*(m.a*(H R+R^2)+m.b*R+m.c)+(m.a*H (H T)+m.b*H T+m.c*T)+m.d*R+m.e

theorem difference (m : Row E) (d : Law H) (n : L-T≠0) :
    m.op H L-m.op H T=(L-T)*multiplier m H L T (ratio H (L-T)) := by
  have e : H (L-T)=ratio H (L-T)*(L-T):=(div_mul_cancel₀ _ n).symm
  have k := log_second d n
  rw [d.sub,d.sub] at k
  rw [d.sub] at e
  unfold Row.op multiplier
  linear_combination L*m.a*k+(L*m.b+m.d)*e

theorem Values.indicial_at (j : Values P m q) (u : Quiet P H)
    (b : Value P L l) (f : Value P T l) (i : Value P R r) :
    Value P (multiplier m H L T R) (q.indicial l r) := by
  have d:=u.small _ f.reg
  have a:=b.mul (((j.a.mul ((u.small _ i.reg).add (i.pow 2))).add (j.b.mul i)).add j.c)
  have c:=((j.a.mul (u.small _ d.reg)).add (j.b.mul d)).add (j.c.mul f)
  convert ((a.add c).add (j.d.mul i)).add j.e using 1
  · rfl
  unfold Row.indicial
  ring
end
end Three.IsoIndicial
