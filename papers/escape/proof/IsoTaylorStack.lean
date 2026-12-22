import IsoTaylorBasic

/-! Rows with no linear term and a regular remainder after the cubic power. -/
namespace Three.IsoTaylor
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}


def join (z x y t : E) := x+z^2*y+z^3*t

def stack (z : E) (m n t : Row E) : Row E :=
  ⟨join z m.a n.a t.a, join z m.b n.b t.b, join z m.c n.c t.c,
   join z m.d n.d t.d, join z m.e n.e t.e, join z m.f n.f t.f⟩

lemma at_join {x y w : E} (v : Value P z 0) (a : Value P x l) (b : Value P y r)
    (c : Value P w Y) : Value P (join z x y w) l := by
  simpa only [join,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_mul,add_zero]
    using (a.add ((v.pow 2).mul b)).add ((v.pow 3).mul c)

lemma at_stack (q p : Row K) (v : Value P z 0) (a : Values P t h) :
    Values P (stack z (lift P q) (lift P p) t) q := by
  have b:=lift_at P q
  have c:=lift_at P p
  exact ⟨at_join v b.a c.a a.a,at_join v b.b c.b a.b,at_join v b.c c.c a.c,
    at_join v b.d c.d a.d,at_join v b.e c.e a.e,at_join v b.f c.f a.f⟩

theorem apply_stack (z : E) (m n t : Row E) (H : E → E) (L : E) :
    (stack z m n t).op H L=m.op H L+z^2*n.op H L+z^3*t.op H L := by
  simp only [Row.op,stack,join]
  ring

abbrev Eqn (P : LineValue.Point K E) (H : E → E) (z L : E) (q p : Row K) (t : Row E) :=
  (stack z (lift P q) (lift P p) t).op H L=0
end
end Three.IsoTaylor
