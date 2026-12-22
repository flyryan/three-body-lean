import TransferCancellation

/-! Eliminate the product of the cofactor and the adjacent coefficient without dividing by the leading term. -/
namespace Three.Transfer
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity SquareClasses


variable {E : Type*} [Field E] {Q : Body E} {q : Coordinates E} {w a e n g y b : E}

def second (g y b : E) := 2*g*b-y*y
def remainder (q : Coordinates E) (w g y : E) :=
  -(2*w*q.t)*(g*q.pd y-q.pd g*y)

lemma square (l : Oblique.Leading Q q w a e n g y b) :
    q.t^2*q.stream (second g y b)=(2*n)*Q.rate q*(g*g)-Q.lower q (g*g)+
      2*a*(g*g)+remainder q w g y := by
  rw [second,remainder,q.law.sub,prodD q.law,prodD q.law,prodD q.law,
    l.fixed,two q.law,prodD (Q.lowerLaw q)]
  linear_combination 2*g*l.third-2*y*l.next

end
end Three.Transfer
