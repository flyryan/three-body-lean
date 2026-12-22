import LockEven
import LockBranch

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! At a branch point j, the logarithm and the rational angular
differential are detected together. -/

namespace Branch
variable (B : Branch P D s r a)
include B

omit [CharZero E] in
lemma core (u v : K) :
    Reads P D (s-P.i a) ((P.i u*s+P.i v)/(s^2+1)) ((u*a+v)/(a+a)) := by
  have n : a+a≠0 := by rw [←two_mul];exact mul_ne_zero (by norm_num) B.pos
  have j:=B.coord.add (P.const a)
  have p:=(((P.const u).mul B.coord).add (P.const v)).div j n
  have e : (s-P.i a)*(s+P.i a)=s^2+1 := by
    have h : (P.i a)^2= -1 := by rw [←map_pow,B.imag,map_neg,map_one]
    linear_combination -h
  have t : s-P.i a≠0 := by
    intro k
    have y:=B.nz
    rw [k,zero_mul,←B.rad] at e
    exact pow_ne_zero 2 y e.symm
  apply Reads.of_value _ B.law
  have b:=j.ne n
  rw [←e]
  convert p using 1
  field_simp

omit [CharZero E] in
lemma even (C H U V W : K) :
    Reads P D (s-P.i a)
      (mix s (P.i C) (P.i H) (P.i U) (P.i V) (P.i W))
      ((8*H*V*a+line C H U V W)/(a+a)) := by
  have z : s^2+1≠0 := B.rad ▸ pow_ne_zero 2 B.nz
  have f : D (skew (P.i C) (P.i H) (P.i U) (P.i V) (P.i W))=0 := by
    simpa only [skew,map_neg,map_add,map_sub,map_mul,map_ofNat] using B.fixed (skew C H U V W)
  have e : D (turn (P.i C) (P.i H) (P.i U) (P.i V) (P.i W))=0 := by
    simpa only [turn,map_neg,map_add,map_sub,map_mul,map_ofNat] using B.fixed (turn C H U V W)
  have d : Value P (s-P.i a) 0 := by simpa only [sub_self] using B.coord.sub (P.const a)
  have h:= (B.core (8*H*V) (line C H U V W)).sub
    (Reads.regular B.law d (P.constant (2*C*V))) B.law
  simp only [map_ofNat,map_mul,map_add,map_sub,line,sub_zero] at h
  exact h.adjust B.law (mixD B.law B.step z _ _ _ _ _ f e)

end Branch

end
end Three.Locked
