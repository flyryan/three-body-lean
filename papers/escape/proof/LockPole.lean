import LockRegular

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! At a simple clock, an order-three pole only uses the second
derivative of the numerator. -/

omit [CharZero K] [CharZero E] in
lemma Reads.square (l : Law D) (n : t≠0) (d : D t=1)
    (v : Value P (D x) a) : Reads P D t (x/t^2) a := by
  have h:=Reads.simple l n v
  apply h.adjust (u:= -(x*t⁻¹)) l
  rw [l.neg,prodD l,LineResidue.inv l n,d]
  field_simp
  ring

lemma Reads.cube (l : Law D) (n : t≠0) (d : D t=1)
    (v : Value P (D (D x)) a) : Reads P D t (x/t^3) (a/2) := by
  have k : Value P (2:E) 2 := by simpa using P.nat 2
  have j : Value P (D (D x* (2:E)⁻¹)) (a/2) := by
    rw [prodD l,LineResidue.half l,mul_zero,add_zero,←div_eq_mul_inv]
    exact v.div k (by norm_num)
  have e:=Reads.square l n d j
  apply e.adjust (u:= -(x*(2:E)⁻¹*t⁻¹*t⁻¹)) l
  simp only [l.neg,prodD l,LineResidue.half l,LineResidue.inv l n,d]
  field_simp
  ring

omit [CharZero K] [CharZero E] in
lemma Reads.away (l : Law D) (n : t≠0) (d : D t=1)
    (v : D x=0) (P : LineValue.Point K E) : Reads P D t (x/t^2) 0 :=
  square l n d (v.symm ▸ P.zero)

lemma Reads.away3 (l : Law D) (n : t≠0) (d : D t=1)
    (v : D x=0) (P : LineValue.Point K E) : Reads P D t (x/t^3) 0 := by
  have h : Value P (D (D x)) 0 := by rw [v,l.zero];exact P.zero
  simpa only [zero_div] using cube l n d h

end
end Three.Locked
