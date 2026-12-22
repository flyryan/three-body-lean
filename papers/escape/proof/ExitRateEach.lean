import ExitRateField

/-! Each first integral of a straight-line inverse cube is algebraic up to a constant. -/
namespace Three.ExitRate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitForce 
variable {E : Type} [Field E] [CharZero E] {s x y z r u v w a b c d : E} {D W : E → E} {k : ℝ →+* E}


omit [CharZero E] in
lemma linear (l : Law D) (t : D s=1) (c₀ : D c=0) (a₀ : D a=0) (d₀ : D d=0) :
    D (c*(s+a)-d)=c := by
  rw [l.sub,prodD l,c₀,d₀,l.add,t,a₀]
  ring

lemma radius (l : Law D) (t : D s=1) (a₀ : D a=0) (b₀ : D b=0)
    (q : r^2=normSq s a b) : r*D r=s+a := by
  have w:=congrArg D q
  simp only [normSq,sq,l.add,prodD l,t,a₀,b₀] at w
  linear_combination w/2

def prim (s r a b u v : E) := (((v-u*a)/b)*(s+a)-u)/r

lemma primitive (l : Law D) (t : D s=1) (a₀ : D a=0) (b₀ : D b=0)
    (u₀ : D u=0) (v₀ : D v=0) (q : r^2=normSq s a b) (n : r≠0) (h : b≠0) :
    D (prim s r a b u v)=term s r u v := by
  have c : D ((v-u*a)/b)=0:=by
    rw [div_eq_mul_inv,prodD l,l.sub,prodD l,u₀,v₀,a₀,LineResidue.inv l h,b₀]
    ring
  have j:=radius l t a₀ b₀ q
  rw [prim,div_eq_mul_inv,prodD l,linear l t c a₀ u₀,LineResidue.inv l n,term]
  unfold normSq at q
  field_simp
  linear_combination (v-u*a)*q - ((v-u*a)*(s+a)-b*u)*j

lemma prim_fixed (s : E) (a₀ : D a=0) (b₀ : D b=0)
    (u₀ : D u=0) (v₀ : D v=0) (q : r^2=normSq s a b) (n : r≠0) (h : b≠0) :
    rigid D s (prim s r a b u v) := by
  have p:=(time D s).add (constants _ a₀)
  have g : rigid D s r := by
    apply rigid.sqrt _ n
    rw [q,normSq,sq]
    exact (p.mul p).add (constants _ b₀)
  have t:=((constants s v₀).sub ((constants s u₀).mul (constants s a₀))).div (constants s b₀) h
  exact (((t.mul p).sub (constants _ u₀)).div g n)

end
end Three.ExitRate
