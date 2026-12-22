import RatioLocalFinal

/-! An algebraic incompatibility test for a quadratic constraint on a forced scalar. -/
namespace Three.RatioConflict
noncomputable section
open Polynomial RatioLocal
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W : E} {g : Clock D s}


def obstruction (L M N P Q R : E) :=
  L*(L*R-P*N)^2-M*(L*R-P*N)*(L*Q-P*M)+N*(L*Q-P*M)^2

omit [CharZero E] in
lemma eliminated (i : L*V^2+M*V+N=0) (j : P*V^2+Q*V+R=0) :
    obstruction L M N P Q R=0 := by
  have h : L*R-P*N= -V*(L*Q-P*M):=by linear_combination L*j-P*i
  rw [obstruction,h]
  linear_combination (L*Q-P*M)^2*i

omit [CharZero E] in
lemma move (f : Law D) (v : D V=A+B*V) (i : L*V^2+M*V+N=0) :
    (D L+2*B*L)*V^2+(D M+2*A*L+B*M)*V+(D N+A*M)=0 := by
  have h:=congrArg D i
  rw [f.add,f.add,prodD f,prodD f,show D (V^2)=2*V*D V by
    rw [pow_two,prodD f];ring,v,f.zero] at h
  linear_combination h

omit [CharZero E] in
lemma value {L₀ M₀ N₀ P₀ Q₀ R₀ : E} (u : at0 g L L₀) (v : at0 g M M₀) (w : at0 g N N₀)
    (x : at0 g P P₀) (y : at0 g Q Q₀) (z : at0 g R R₀) :
    at0 g (obstruction L M N P Q R) (obstruction L₀ M₀ N₀ P₀ Q₀ R₀) := by
  have c:=(u.mul z).sub (x.mul w)
  have d:=(u.mul y).sub (x.mul v)
  exact ((u.mul (c.pow 2)).sub ((v.mul c).mul d)).add (w.mul (d.pow 2))

end
end Three.RatioConflict
