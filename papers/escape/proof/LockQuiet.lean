import LockFree
import LockReadMix

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

namespace Branch
variable (B : Branch P D s r a)
include B

omit [CharZero K] [CharZero E] in
lemma zero : Value P (s-P.i a) 0 := by simpa only [sub_self] using B.coord.sub (P.const a)

omit [CharZero K] [CharZero E] in
lemma quiet (h : Two P D x) : Silent P D (s-P.i a) x := .reg h.reg B.zero B.law

variable {p q A C H Z : E}

lemma shell (hx : Two P D x) (hy : Two P D y) (hz : Two P D z) :
    Silent P D (s-P.i a) (part r x y z) := by
  intro m k
  rw [part,mul_add,mul_add,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
  have i:=k.mul hx B.law
  have j:=k.mul hy B.law
  have w:=k.mul hz B.law
  exact ((B.odd1 i.reg).append (B.odd3 j.reg j.vel) B.law).append (B.odd5 w) B.law

lemma quietLeaf (jp : Two P D p) (jq : Two P D q) (ju : Two P D u) (jv : Two P D v)
    (ja : Two P D A) (jb : Two P D H) (jc : Two P D C) (jz : Two P D Z) :
    Silent P D (s-P.i a) (leaf s r p q u v A H C Z) := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have h3 : Two P D 3 := by simpa using Two.num P l B.fixed 3
  unfold leaf
  apply B.shell
  all_goals repeat' first | assumption | apply Two.add | apply Two.mul | apply Two.neg

omit [CharZero E] in
lemma quietNorth (jp : Two P D p) (jq : Two P D q) (jh : Two P D H) :
    Silent P D (s-P.i a) (north s r H p q) := by
  intro m k
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have h:=k.mul (((j.mul jq l).sub jp l)) l
  have g:=k.mul ((jh.sub j l).mul ((j.mul jp l).add jq l) l) l
  rw [north,mul_sub,←mul_div_assoc,←mul_div_assoc]
  simpa only [sub_zero] using (B.odd1 h.reg).sub (B.odd3 g.reg g.vel) l

lemma quietSame (jp : Two P D p) (jq : Two P D q) (ju : Two P D u) (jv : Two P D v) :
    Silent P D (s-P.i a) (same s r p q u v) := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have h2 : Two P D 2 := by simpa using Two.num P l B.fixed 2
  have h6 : Two P D 6 := by simpa using Two.num P l B.fixed 6
  unfold same
  refine (B.quiet ?_).sub (B.quietLeaf jp jq ju jv j ?_ ?_ ?_) l
  all_goals repeat' first | assumption | apply Two.add | apply Two.sub | apply Two.mul | apply Two.neg

lemma quietDual (jp : Two P D p) (jq : Two P D q) (ju : Two P D u) (jv : Two P D v)
    (jh : Two P D H) (jc : Two P D C) :
    Silent P D (s-P.i a)
      (-2*C*q*v+2*leaf s r (-p) (-q) (-u) (-v) (C*s-2*H)
        (2*H*q-C*p) (2*H*v-C*u) (2*(C*s-2*H)*q*v)) := by
  have l:=B.law
  have j:=Two.time B.coord B.step l
  have h2 : Two P D 2 := by simpa using Two.num P l B.fixed 2
  refine (B.quiet ?_).add ((B.quietLeaf (jp.neg l) (jq.neg l)
    (ju.neg l) (jv.neg l) ?_ ?_ ?_ ?_).mul h2 l) l
  all_goals repeat' first | assumption | apply Two.sub | apply Two.mul | apply Two.neg

end Branch

end
end Three.Locked
