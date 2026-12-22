import LockRadial

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

namespace Radial
variable {h : K} (B : Radial P D s r h d)
include B

omit [CharZero K] [CharZero E] in
lemma value (p u v : K) :
    Value P (east s r (P.i h) (P.i p) 0 (P.i u) (P.i v)) (p*(-u+h*v)/d^3) := by
  have a:=B.coord
  have g:=P.const h
  have b:=P.const p
  have i:=P.const u
  have j:=P.const v
  have f:=P.one.add (g.mul a)
  have n:=B.unit
  have J:=(a.mul i).add j
  have M:=a.mul b
  have y:=(((g.mul b).mul J).add ((g.mul (i.sub (a.mul j))).mul M)).add (f.mul (b.mul i))
  have z : Value P (3:E) 3 := by simpa using P.nat 3
  have Y:=(((z.mul f).mul M).mul J).div (B.root.pow 5) (pow_ne_zero _ n)
  have T:=(((g.mul (b.mul j).neg).div B.root n).add
    (y.neg.div (B.root.pow 3) (pow_ne_zero _ n))).add Y
  simp only [east,leaf,part,mul_zero,zero_mul,sub_zero,zero_sub,add_zero]
  convert T using 1
  field_simp
  linear_combination (h*p*v*(d^2+3)+3*h^2*p*u)*B.size

lemma middle (p u v : K) :
    Value P (D (((P.i h*P.i p+0)*(-P.i v+north s r (P.i h) (P.i u) (P.i v))+
      (P.i h*P.i u+P.i v)*(-0+north s r (P.i h) (P.i p) 0))*(2:E)⁻¹))
      (2*h*p*(h*u+v)/d^3) := by
  have n:=B.unit
  have l:=B.law
  have a:=P.const h
  have b:=P.const p
  have i:=P.const u
  have j:=P.const v
  have m : Value P (2:E) 2 := by simpa using P.nat 2
  have X:=(((a.mul b).mul (B.dy u v)).add (((a.mul i).add j).mul (B.dy p 0))).mul (m.inv (by norm_num))
  simp only [add_zero,neg_zero,zero_add,prodD l,l.add,l.neg,B.fixed,LineResidue.half l,
    zero_mul,mul_zero]
  rw [map_zero] at X
  convert X using 1
  field_simp
  ring

omit [CharZero K] [CharZero E] in
lemma last (p u v : K) :
    Value P (D (D ((P.i h*P.i p+0)*(P.i h*P.i u+P.i v)*ray s r (P.i h))))
      (h*p*(h*u+v)*(-1/d^3)) := by
  have l:=B.law
  simp only [add_zero,prodD l,l.add,B.fixed,mul_zero,zero_mul,zero_add]
  exact (((P.const h).mul (P.const p)).mul (((P.const h).mul (P.const u)).add (P.const v))).mul B.ddray

lemma projected (p u v : K) (n : s-P.i h≠0) :
    Reads P D (s-P.i h) (axis s r (P.i h) (P.i p) 0 (P.i u) (P.i v))
      (p*((5*h^2-2)*u+7*h*v)/(2*d^3)) := by
  have l:=B.law
  have x:=Reads.simple l n (B.value p u v)
  have y:=Reads.square l n B.drift (B.middle p u v)
  have z:=Reads.cube l n B.drift (B.last p u v)
  unfold axis
  rw [mul_zero,zero_mul,zero_add,div_eq_mul_inv _ (2:E)]
  convert (x.add y l).sub z l using 1
  · rfl
  have m:=B.unit
  field_simp
  ring

end Radial

end
end Three.Locked
