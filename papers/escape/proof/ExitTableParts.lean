import ExitTableInputs

/-! The term in a product of two radicals. -/
namespace Three.ExitTable
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}


def Diagram.term (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (r : Edge → E) (X : Test K) (e f : Edge) :=
  i (k (P.wt e f)) *
    ExitUnits.term i (s+i (k (P.pos e))) (r e*r f) (k (P.h e)) (k (P.h f))
      (k (P.step e f)) (k (P.dot e f)) (k (P.area e f)) (X.u e) (X.u f)
        (X.x e) (X.x f) (X.mix P k e f)

def Diagram.pairs (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (r : Edge → E) (X : Test K) (l e f : Edge) :=
  P.term k i s r X e f + (P.term k i s r X e l+P.term k i s r X f l)

variable {P : Diagram}

omit [CharZero E] [CharZero K] in
lemma square (q : Roots (i.comp k) s r P.pos P.heights) (e : Edge) :
    r e ^ 2 = radius (i (k (P.h e))) (s+i (k (P.pos e))) := by
  simpa only [Diagram.heights,radius,ExitPulse.normSq,RingHom.comp_apply,map_pow]
    using q.square e

omit [CharZero E] [CharZero K] in
lemma advance (P : Diagram) (i : K →+* E) (k : ℝ →+* K) (s : E) (e f : Edge) :
    s+i (k (P.pos f)) = s+i (k (P.pos e))+i (k (P.step e f)) := by
  rw [Diagram.step,map_sub,map_sub]
  ring

omit [CharZero E] [CharZero K] in
lemma double (q : Roots (i.comp k) s r P.pos P.heights) (e f : Edge) :
    (r e*r f)^2=size (i (k (P.h e))) (i (k (P.h f))) (i (k (P.step e f)))
      (s+i (k (P.pos e))) := by
  rw [mul_pow,square q,square q,size,←advance]

end
end Three.ExitTable
