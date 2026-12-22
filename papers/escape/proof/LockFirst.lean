import LockQuiet

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

namespace Branch
variable (B : Branch P D s r a)
include B

lemma quietAxis (p q u v : E) {h : K} (n : a-h≠0)
    (jp : Two P D p) (jq : Two P D q) (ju : Two P D u) (jv : Two P D v) :
    Silent P D (s-P.i a) (axis s r (P.i h) p q u v) := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have jh:=Two.const P l B.fixed h
  have e:=j.sub jh l
  have b:=B.coord.sub (P.const h)
  have h1:=Two.one P l
  have h2 : Two P D 2 := by simpa using Two.num P l B.fixed 2
  have i : Value P (2:E) 2 := by simpa using P.nat 2
  have X : Silent P D (s-P.i a) (east s r (P.i h) p q u v) := by
    unfold east
    refine B.quietLeaf jp jq ju jv ?_ ?_ ?_ ?_
    all_goals repeat' first | assumption | apply Two.add | apply Two.sub | apply Two.mul
  have y:= (B.quiet (jv.neg l)).add (B.quietNorth ju jv jh) l
  have z:= (B.quiet (jq.neg l)).add (B.quietNorth jp jq jh) l
  have m:= (jh.mul jp l).add jq l
  have k:= (jh.mul ju l).add jv l
  have d : Silent P D (s-P.i a) ((1+P.i h*s)/r) := by
    intro w g
    rw [←mul_div_assoc]
    exact B.odd1 (g.mul (h1.add (jh.mul j l) l) l).reg
  unfold axis
  refine (((B.quiet ?_).add X l).div e l b n |>.add
    ((((y.mul m l).add (z.mul k l) l).div h2 l i (by norm_num)).div
      (e.pow l 2) l (b.pow 2) (pow_ne_zero 2 n)) l).sub
    ((((B.quiet (jh.neg l)).add d l).mul (m.mul k l) l).div
      (e.pow l 3) l (b.pow 3) (pow_ne_zero 3 n)) l
  repeat' first | assumption | apply Two.mul | apply Two.neg

lemma read (h p q u v A W C Z : K) (n : a-h≠0) :
    Reads P D (s-P.i a)
      (body s r (P.i h) (P.i p) (P.i q) (P.i u) (P.i v) (P.i A) (P.i W) (P.i C) (P.i Z))
      (W*((8*h*(q*v)*a+line (1-h^2) h (p*u) (q*v) (p*v+q*u))/(a+a))) := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have k:=Two.const P l B.fixed
  have b:=B.coord.sub (P.const h)
  have d:=B.even (1-h^2) h (p*u) (q*v) (p*v+q*u)
  have e:=B.quietDual (k p) (k q) (k u) (k v) (k h) (k (1-h^2))
  simp only [map_sub,map_pow,map_mul,map_add,map_one] at d e
  have f:=((B.quietSame (k p) (k q) (k u) (k v)).mul (k A) l).read l
  have g:=(d.append (e.read l) l).scale W l (B.fixed W)
  have y:=((B.quietAxis _ _ _ _ n (k p) (k q) (k u) (k v)).mul (k C) l).read l
  have z:=(B.quiet ((k Z).div ((j.sub (k h) l).pow l 4) l (b.pow 4) (pow_ne_zero 4 n))).read l
  simpa only [zero_add,body,dual] using ((f.add g l).append y l).append z l

end Branch

end
end Three.Locked
