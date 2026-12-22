import LineWedgeShape

/-! Transcendence of the shape and the nonzero constant coefficient of the cubic test. -/
namespace Three.LineWedge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {a b c : K}
  {s x A B : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem not_root (l : Law D) (f : ∀ r, D (i r)=0) (h : D s=1)
    (p : K[X]) (n : p≠0) : eval₂ i s p≠0 :=
  fun e => one_ne_zero (h.symm.trans ((show AlgebraicOver i s from ⟨p,n,e⟩).fixed l f))

omit [CharZero E] in
theorem cubic (l : Law D) (f : ∀ r, D (i r)=0) (h : D s=1) (n : b+c≠0) (a : K) :
    i a*s^3+i b*(1+s)^3+i c ≠ 0 := by
  let p : K[X] := C a*X^3+C b*(1+X)^3+C c
  have o : p≠0 := by
    intro e
    have z := congrArg (Polynomial.eval 0) e
    exact n (by simpa [p] using z)
  have e := not_root l f h p o
  simpa only [p,eval₂_C,eval₂_X,eval₂_mul,eval₂_pow,eval₂_one,eval₂_add] using e

theorem nonzero (l : Law D) (f : ∀ r, D (i r)=0) (h : D s=1)
    (n : b+c≠0) (m : a+b+c≠0) :
    wedge D (turn (i a) (i b) (i c) s) (LineBalance.first (i a) (i b) (i c) s) ≠ 0 := by
  have o : s≠0 := fun e => one_ne_zero (h.symm.trans (by rw [e,l.zero]))
  have p : 1+s≠0 := by
    intro e
    have v := congrArg D e
    rw [l.add,l.one,h,l.zero,zero_add] at v
    exact one_ne_zero v
  have u : i a+i b+i c≠0 := by rw [←map_add,←map_add]; exact (map_ne_zero i).mpr m
  rw [identity l h o p (f a) (f b) (f c)]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero u) (cubic l f h n a))
    (mul_ne_zero (pow_ne_zero _ o) (pow_ne_zero _ p))

end
end Three.LineWedge
