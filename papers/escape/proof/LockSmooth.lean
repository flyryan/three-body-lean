import LockEast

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
lemma regularSame (p q u v : K) :
    Reads P D (s-P.i h) (same s r (P.i p) (P.i q) (P.i u) (P.i v)) 0 := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have f:=Two.const P l B.fixed
  have i:=f p
  have k:=f q
  have m:=f u
  have n:=f v
  have y : Two P D 2 := by simpa using Two.num P l B.fixed 2
  have w : Two P D 3 := by simpa using Two.num P l B.fixed 3
  have z : Two P D 6 := by simpa using Two.num P l B.fixed 6
  apply Reads.regular l B.zero
  apply Two.reg (D:=D)
  unfold same
  refine Two.sub ?_ (Two.leaf B.two j i k m n j ?_ ?_ ?_ l w) l
  all_goals repeat' first | assumption | apply Two.add | apply Two.sub | apply Two.mul | apply Two.neg

omit [CharZero K] [CharZero E] in
lemma regularDual (p q u v c : K) :
    Reads P D (s-P.i h) (dual s r (P.i h) (P.i c) (P.i p) (P.i q) (P.i u) (P.i v)) 0 := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have f:=Two.const P l B.fixed
  have i:=f p
  have k:=f q
  have m:=f u
  have n:=f v
  have a:=f h
  have b:=f c
  have x:=Two.one P l
  have y : Two P D 2 := by simpa using Two.num P l B.fixed 2
  have w : Two P D 3 := by simpa using Two.num P l B.fixed 3
  have z : Two P D 4 := by simpa using Two.num P l B.fixed 4
  have e : Two P D (s^2+1)⁻¹ := by rw [←B.rad,←inv_pow];exact B.two.pow l 2
  apply Reads.regular l B.zero
  apply Two.reg (D:=D)
  unfold dual
  refine Two.add ?_ (Two.add ?_ (y.mul (Two.leaf B.two j (i.neg l) (k.neg l) (m.neg l)
    (n.neg l) ?_ ?_ ?_ ?_ l w) l) l) l
  · simp only [mix,grid,div_eq_mul_inv,←inv_pow]
    repeat' first | assumption | apply Two.add | apply Two.sub | apply Two.mul | apply Two.pow
  all_goals repeat' first | assumption | apply Two.sub | apply Two.mul | apply Two.neg

lemma read (p u v A W C Z : K) (n : s-P.i h≠0) :
    Reads P D (s-P.i h)
      (body s r (P.i h) (P.i p) 0 (P.i u) (P.i v) (P.i A) (P.i W) (P.i C) (P.i Z))
      (C*(p*((5*h^2-2)*u+7*h*v)/(2*d^3))) := by
  have l:=B.law
  have f:=B.fixed
  have z:=(B.regularSame p 0 u v).scale A l (f A)
  have j:=(B.regularDual p 0 u v (1-h^2)).scale W l (f W)
  have k:=(B.projected p u v n).scale C l (f C)
  have m:=Reads.away4 l n B.drift (f Z) f
  simpa only [body,map_zero,map_one,map_pow,map_sub,mul_zero,zero_add] using
    (((z.add j l).add k l).append m l)

end Radial

end
end Three.Locked
