import ExitRateSum

/-! Differentiate a cubic relation modulo fixed quantities. -/
namespace Three.ExitRate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitForce 
variable {E : Type} [Field E] [CharZero E] {s x y z r u v w a b c d : E} {D W : E → E} {k : ℝ →+* E}


omit [CharZero E] in
lemma rigid.numeral (D : E → E) (s : E) (n : ℕ) : rigid D s n :=
  fun _ u=>LineField.number u.1 n

omit [CharZero E] in
lemma rigid.sq (p : rigid D s x) : rigid D s (x^2) := by
  rw [pow_two]
  exact p.mul p

omit [CharZero E] in
lemma rigid.cube (p : rigid D s x) : rigid D s (x^3) := by
  rw [pow_succ]
  exact p.sq.mul p

lemma leading (l : Law D) (t : D s=1)
    (a₀ : rigid D s (D a)) (b₀ : rigid D s (D b))
    (c₀ : rigid D s (D c)) (d₀ : rigid D s (D d))
    (q : rigid D s (s^3*a+s^2*b+s*c+d)) : rigid D s a := by
  have r:=time D s
  have d₂ : D (s^2)=2*s := by rw [sq,prodD l,t];ring
  have d₃ : D (s^3)=3*s^2 := by rw [pow_succ,prodD l,d₂,t];ring
  have f : rigid D s (3*s^2*a+2*s*b+c) := by
    have p:=(q.derivative l t).sub (((r.cube.mul a₀).add (r.sq.mul b₀)).add
      ((r.mul c₀).add d₀))
    simp only [l.add,prodD l,d₂,d₃,t] at p
    convert p using 1
    ring
  have w₂ : rigid D s 2:=rigid.numeral D s 2
  have w₃ : rigid D s 3:=rigid.numeral D s 3
  have g : rigid D s (6*s*a+2*b) := by
    have p:=(f.derivative l t).sub ((((w₃.mul r.sq).mul a₀).add
      ((w₂.mul r).mul b₀)).add c₀)
    have l₂ : D 2=0:=LineField.number l 2
    have l₃ : D 3=0:=LineField.number l 3
    simp only [l.add,prodD l,d₂,t,l₂,l₃] at p
    convert p using 1
    ring
  have w₆ : rigid D s 6:=rigid.numeral D s 6
  have p:=(g.derivative l t).sub (((w₆.mul r).mul a₀).add (w₂.mul b₀))
  have l₂ : D 2=0:=LineField.number l 2
  have l₆ : D 6=0:=LineField.number l 6
  simp only [l.add,prodD l,t,l₂,l₆] at p
  convert p.div w₆ (by norm_num) using 1
  ring

end
end Three.ExitRate
