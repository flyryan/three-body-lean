import IsoParametersFinal

/-! An equation quadratic in a function and its first two logarithmic derivatives. -/
namespace Three.IsoIndicial
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r : K} {H : E → E}


structure Row (E : Type*) where
  a : E
  b : E
  c : E
  d : E
  e : E
  f : E

def Row.op (m : Row E) (H : E → E) (L : E) :=
  L*(m.a*H (H L) + m.b*H L + m.c*L) + m.d*H L + m.e*L + m.f

def Row.leading (m : Row K) (l : K) := m.c*l^2+m.e*l+m.f
def Row.pole (m : Row K) (r : K) := m.a*r^2+m.b*r+m.c
def Row.indicial (m : Row K) (l r : K) :=
  m.a*l*r^2+(m.b*l+m.d)*r+2*m.c*l+m.e

structure Values (P : LineValue.Point K E) (m : Row E) (q : Row K) : Prop where
  a : Value P m.a q.a
  b : Value P m.b q.b
  c : Value P m.c q.c
  d : Value P m.d q.d
  e : Value P m.e q.e
  f : Value P m.f q.f

variable {m : Row E} {q : Row K}

theorem Values.root (j : Values P m q) (u : Quiet P H) (b : Value P L l)
    (e : m.op H L = 0) : q.leading l = 0 := by
  have t := u.small _ b.reg
  have s := u.small _ t.reg
  have k := (((b.mul (((j.a.mul s).add (j.b.mul t)).add (j.c.mul b))).add (j.d.mul t)).add
    (j.e.mul b)).add j.f
  have w : q.leading l = l*(q.a*0+q.b*0+q.c*l)+q.d*0+q.e*l+q.f := by
    unfold Row.leading;ring
  rw [w]
  exact k.unique (e.symm ▸ P.zero : Value P (m.op H L) 0)

lemma log_second (d : Law H) (v : L≠0) :
    H (H L) = (H (ratio H L)+(ratio H L)^2)*L := by
  have a : H L=ratio H L*L := (div_mul_cancel₀ _ v).symm
  have b:=congrArg H a
  rw [prodD d] at b
  linear_combination b + ratio H L * a
end
end Three.IsoIndicial
