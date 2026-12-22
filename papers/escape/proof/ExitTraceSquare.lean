import ExitTraceDescend

/-! The change of unknown which removes a pair of radicals. -/
namespace Three.ExitTrace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitHermite
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}


omit [CharZero E] in
lemma shift (l : Law D) (d : D s=1) (f : D x=0) (a : D y=0) (b : D z=0) :
    D (size x y z s) = 2*drift x y z s := by
  simp only [size,radius,drift,sq,prodD l,l.add,d,f,a,b]
  ring

lemma clear (l : Law D) (d : D s=1) (f : D x=0) (a : D y=0) (b : D z=0)
    (q : r^2=size x y z s) (n : r≠0) (p : made D (u/r^3)) :
    ∃ B,size x y z s * D B - drift x y z s * B=u := by
  have c:=congrArg D q
  rw [sq,prodD l,shift l d f a b] at c
  obtain ⟨t,k⟩:=p
  rw [eq_div_iff (pow_ne_zero 3 n)] at k
  refine ⟨r*t,?_⟩
  rw [prodD l,←q]
  apply mul_left_cancel₀ (by norm_num : (2:E) ≠ 0)
  linear_combination r*t*c + 2*k

end
end Three.ExitTrace
