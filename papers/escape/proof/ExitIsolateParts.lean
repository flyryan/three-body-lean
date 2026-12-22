import ExitIsolateCancel

/-! Use a change of just one root to separate the term on the complementary pair. -/
namespace Three.ExitIsolate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}


omit [CharZero E] [CharZero K] [IsAlgClosed K] in
lemma split_l (Z : Test K) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (r : Edge → E) (P : Diagram) (d : e≠l) (t : f≠l) :
    P.pairs k i s (ExitSheet.flip l r) Z l e f =
      P.term k i s r Z e f - (P.term k i s r Z e l+P.term k i s r Z f l) := by
  have n (x : E) : (-x)^3= -x^3:=by ring
  simp only [Diagram.pairs,Diagram.term,ExitUnits.term,ExitSheet.flip,d,t,
    ite_false,ite_true,mul_neg,n,div_neg,mul_neg,sub_eq_add_neg]
  abel

omit [CharZero E] [CharZero K] [IsAlgClosed K] in
lemma split_e (Z : Test K) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (r : Edge → E) (P : Diagram) (d : l≠e) (t : f≠e) :
    P.pairs k i s (ExitSheet.flip e r) Z l e f =
      P.term k i s r Z f l - (P.term k i s r Z e f+P.term k i s r Z e l) := by
  have n (x : E) : (-x)^3= -x^3:=by ring
  simp only [Diagram.pairs,Diagram.term,ExitUnits.term,ExitSheet.flip,d,t,
    ite_false,ite_true,neg_mul,n,div_neg,mul_neg]
  abel

end
end Three.ExitIsolate
