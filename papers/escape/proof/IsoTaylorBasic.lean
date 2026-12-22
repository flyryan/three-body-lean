import IsoIndicialFinal

/-! A constant row, its quadratic residual and linear differential part. -/
namespace Three.IsoTaylor
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}


def lift (P : LineValue.Point K E) (q : Row K) : Row E :=
  ⟨P.i q.a,P.i q.b,P.i q.c,P.i q.d,P.i q.e,P.i q.f⟩

theorem lift_at (P : LineValue.Point K E) (q : Row K) : Values P (lift P q) q :=
  ⟨P.const _,P.const _,P.const _,P.const _,P.const _,P.const _⟩

def lin (P : LineValue.Point K E) (q : Row K) (l : K) (H : E → E) (W : E) :=
  P.i (q.a*l)*H (H W) + P.i (q.b*l+q.d)*H W + P.i (2*q.c*l+q.e)*W

def quad (m : Row E) (H : E → E) (W : E) :=
  m.a*H (H W) + m.b*H W + m.c*W

theorem expand (P : LineValue.Point K E) (q : Row K) (l : K) (d : Law H)
    (f : H (P.i l) = 0) (L : E) :
    (lift P q).op H L = P.i (q.leading l) + lin P q l H (L-P.i l)
      + (L-P.i l)*quad (lift P q) H (L-P.i l) := by
  unfold Row.op lin quad
  rw [d.sub,f,sub_zero]
  simp only [lift,Row.leading,map_add,map_mul,map_pow,map_ofNat]
  ring

theorem trivial_row (P : LineValue.Point K E) (q : Row K) (l : K) (d : Law H)
    (f : H (P.i l) = 0) :
    (lift P q).op H (P.i l) = P.i (q.leading l) := by
  rw [expand P q l d f,sub_self]
  simp [lin,d.zero]

theorem evaluate (j : Values P m q) (u : Quiet P H) (b : Value P L l) :
    Value P (m.op H L) (q.leading l) := by
  have y:=u.small _ b.reg
  have k:=(((b.mul (((j.a.mul (u.small _ y.reg)).add (j.b.mul y)).add (j.c.mul b))).add
      (j.d.mul y)).add (j.e.mul b)).add j.f
  convert k using 1
  · rfl
  unfold Row.leading
  ring
end
end Three.IsoTaylor
