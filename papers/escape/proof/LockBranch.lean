import LockRegular

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! No odd principal part of order at most five contributes a residue
over a simple zero of z²+1. Only two derivatives of the coefficient occur. -/

structure Branch (P : LineValue.Point K E) (D : E → E) (s r : E) (a : K) : Prop where
  law : Law D
  fixed : ∀ b, D (P.i b)=0
  step : D s=1
  coord : Value P s a
  imag : a^2= -1
  rad : r^2=s^2+1
  nz : r≠0
  rate : D r=s/r
  small : Value P r 0

namespace Branch

variable (B : Branch P D s r a)
include B
omit [CharZero K] [CharZero E] in
lemma pos : a≠0 := by
  have h:=B.imag
  rintro rfl
  simp at h

omit [CharZero K] [CharZero E] in
lemma base : s≠0 := B.coord.ne B.pos

omit [CharZero E] in
lemma odd1 (h : x∈P.S) : Reads P D (s-P.i a) (x/r) 0 := by
  have n : a+a≠0 := by rw [←two_mul];exact mul_ne_zero (by norm_num) B.pos
  have v:=B.coord.add (P.const a)
  have j:=v.ne n
  have b:=P.S.mul_mem h (v.unit n)
  have u : (s-P.i a)*(s+P.i a)=r^2 := by
    rw [B.rad]
    have e : (P.i a)^2= -1 := by rw [←map_pow,B.imag,map_neg,map_one]
    linear_combination -e
  have z:=small_product B.small b
  apply Reads.of_value _ B.law
  rw [show (s-P.i a)*(x/r)=r*(x*(s+P.i a)⁻¹) by
    have y:=B.nz
    field_simp
    linear_combination x*u]
  exact z

omit [CharZero E] in
lemma odd3 (h : x∈P.S) (k : D x∈P.S) : Reads P D (s-P.i a) (x/r^3) 0 := by
  have s₀:=B.base
  have r₀:=B.nz
  have w : D (x*s⁻¹) ∈ P.S := by
    rw [prodD B.law,LineResidue.inv B.law s₀,B.step]
    have n:=B.coord.unit B.pos
    exact P.S.add_mem (P.S.mul_mem k n)
      (P.S.mul_mem h (P.S.mul_mem (P.S.neg_mem P.S.one_mem) (P.S.pow_mem n 2)))
  apply (B.odd1 w).adjust (u:= -(x*s⁻¹*r⁻¹)) B.law
  rw [B.law.neg,prodD B.law _ r⁻¹,LineResidue.inv B.law r₀,B.rate]
  field_simp
  ring

lemma odd5 (h : Two P D x) : Reads P D (s-P.i a) (x/r^5) 0 := by
  have s₀:=B.base
  have r₀:=B.nz
  have c : Value P (3:E) 3 := by simpa using P.nat 3
  have m : D (3:E)=0 := by
    simpa only [map_ofNat] using B.fixed (3:K)
  have w:=((h.mul ((Two.time B.coord B.step B.law).inv B.law B.coord B.pos)
    B.law).div (Two.fixed c.reg m B.law) B.law c (by norm_num))
  apply (B.odd3 w.vel w.acc).adjust (u:= -((x*s⁻¹/3)*r⁻¹*r⁻¹*r⁻¹)) B.law
  have l:=B.law
  rw [l.neg,prodD l,prodD l,prodD l,LineResidue.inv l r₀,B.rate]
  field_simp
  ring

end Branch

end
end Three.Locked
