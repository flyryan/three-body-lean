import LockClock
import LockPole

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Radial pole at h. For Y=(h-s)/r and X=(1+h s)/r these are
the derivatives in a second direction, in the variable s. -/

omit [CharZero K] in
lemma Reads.away4 (l : Law D) (n : t≠0) (d : D t=1)
    (b : D x=0) (f : ∀ a,D (P.i a)=0) : Reads P D t (x/t^4) 0 := by
  have m : D (3:E)=0 := by simpa only [map_ofNat] using f 3
  have z : Reads P D t 0 0 := Reads.of_value (by rw [mul_zero];exact P.zero) l
  apply z.adjust (u:= -(x*(3:E)⁻¹*t⁻¹*t⁻¹*t⁻¹)) l
  simp only [l.neg,prodD l,b,d,LineResidue.inv l n,LineResidue.inv l (by norm_num : (3:E)≠0),m]
  field_simp
  ring

structure Radial (P : LineValue.Point K E) (D : E → E) (s r : E) (h d : K) : Prop where
  law : Law D
  fixed : ∀ b, D (P.i b)=0
  step : D s=1
  coord : Value P s h
  rad : r^2=s^2+1
  unit : d≠0
  rate : D r=s/r
  root : Value P r d
  size : d^2=h^2+1

namespace Radial
variable {h p q i j : K} (B : Radial P D s r h d)
include B

omit [CharZero K] [CharZero E] in
lemma zero : Value P (s-P.i h) 0 := by simpa only [sub_self] using B.coord.sub (P.const h)

omit [CharZero K] [CharZero E] in
lemma base : r≠0 := B.root.ne B.unit

omit [CharZero K] [CharZero E] in
lemma drift : D (s-P.i h)=1 := by rw [B.law.sub,B.step,B.fixed,sub_zero]

omit [CharZero K] [CharZero E] in
lemma two : Two P D r⁻¹ :=
  Two.rinv B.root B.unit B.law B.rate B.step B.coord.reg

omit [CharZero K] [CharZero E] in
lemma dy (p q : K) : Value P (D (north s r (P.i h) (P.i p) (P.i q))) ((2*q+2*h*p)/d^3) := by
  have l:=B.law
  let x:=P.i p
  let y:=P.i q
  have n:=B.base
  have j : D (north s r (P.i h) x y) =
      y/r-(s*y-x)*s/r^3 + (s*x+y)/r^3 -
      (P.i h-s)*(x/r^3-3*s*(s*x+y)/r^5) := by
    unfold north x y
    simp only [div_eq_mul_inv,show (r^3)⁻¹=r⁻¹*r⁻¹*r⁻¹ by ring,prodD l,l.sub,l.add,
      B.fixed,B.step,LineResidue.inv l n,B.rate]
    field_simp
    ring
  have c:=B.root
  have a:=B.coord
  have u:=P.const p
  have v:=P.const q
  have hd:=B.unit
  have J:=c.pow 3
  have m:=pow_ne_zero 3 hd
  have b:=(a.mul u).add v
  have e : Value P (3:E) 3 := by simpa using P.nat 3
  have V:=(((v.div c hd).sub ((((a.mul v).sub u).mul a).div J m)).add (b.div J m)).sub
    (((P.const h).sub a).mul ((u.div J m).sub ((((e.mul a).mul b)).div (c.pow 5) (pow_ne_zero 5 hd))))
  change Value P (D (north s r (P.i h) x y)) _
  rw [j]
  convert V using 1
  rw [sub_self,zero_mul, sub_zero]
  field_simp
  linear_combination -q*B.size

def ray (s r h : E) := -h+(1+h*s)/r

omit [CharZero K] [CharZero E] in
lemma dray : D (ray s r (P.i h)) = (P.i h-s)/r^3 := by
  have l:=B.law
  have n:=B.base
  unfold ray
  simp only [div_eq_mul_inv,l.neg,l.add,prodD l,l.one,B.fixed,B.step,
    LineResidue.inv l n,B.rate]
  field_simp
  linear_combination P.i h*B.rad

omit [CharZero K] [CharZero E] in
lemma ddray : Value P (D (D (ray s r (P.i h)))) (-1/d^3) := by
  have l:=B.law
  have n:=B.base
  have hd:=B.unit
  rw [B.dray]
  have j : D ((P.i h-s)/r^3)= -1/r^3+3*(s-P.i h)*s/r^5 := by
    simp only [div_eq_mul_inv,show (r^3)⁻¹=r⁻¹*r⁻¹*r⁻¹ by ring,prodD l,l.sub,B.fixed,B.step,
      LineResidue.inv l n,B.rate]
    field_simp
    ring
  rw [j]
  have e : Value P (3:E) 3 := by simpa using P.nat 3
  simpa using (P.one.neg.div (B.root.pow 3) (pow_ne_zero 3 hd)).add
    (((e.mul B.zero).mul B.coord).div (B.root.pow 5) (pow_ne_zero 5 hd))

end Radial

end
end Three.Locked
