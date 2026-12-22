import ExitDoubleRatio

/-! A nonzero mixed product leaves a rational function with a simple pole. -/
namespace Three.ExitDouble
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite ExitPair
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


def part (a c q m x y w t : K) :=
  w*t*radius a t + m*(-c*a^2+q*a*t)+(a*x+y)*(-c*t-a*q)

omit [CharZero K] in
lemma remove (p : Param i s j) (l : Law D) (d : D s=1) (f : ∀ a,D (i a)=0)
    (a c q m x y w : K) :
    integrates j D s (i a) (-(i a)) 0
      (numerator (i a) (-(i a)) 0 (i c) (i q) (i m) (i x) (i y) (i w) s +
        i (w*a^2)*radius (i a) s^2) := by
  refine ⟨part (i a) (i c) (i q) (i m) (i x) (i y) (i w) s,?_,?_⟩
  · have u (a : K) : i a ∈ j.fieldRange := ⟨_,p.base a⟩
    have t : s∈j.fieldRange:=⟨_,p.var⟩
    unfold part radius
    repeat' first | apply j.fieldRange.sub_mem | apply j.fieldRange.mul_mem |
      apply j.fieldRange.add_mem | apply j.fieldRange.neg_mem |
      apply j.fieldRange.pow_mem | exact t | apply u
  · simp only [part,drift,size,numerator,crossTerm,radius,sq,prodD l,l.add,l.sub,l.neg,
      d,f,map_mul]
    ring

theorem required [IsAlgClosed K] (p : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (n : a≠0)
    (e : integrates j D s (i a) (-(i a)) 0
      (numerator (i a) (-(i a)) 0 (i c) (i q) (i m) (i x) (i y) (i w) s)) :
    w=0 := by
  have t:=(remove p l d f a c q m x y w).sub l e
  rw [add_sub_cancel_left] at t
  exact (mul_eq_zero.mp (simple_term p l d f n t)).resolve_right (pow_ne_zero 2 n)

end
end Three.ExitDouble
