import ExitTableFinal

/-! The contribution of one edge pair under sign reversal. -/
namespace Three.ExitEven
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}


def base (P : Diagram) (X : Test ℝ) (e f : Edge) :=
  P.wt e f*(X.Z e f/(P.h e*P.h f))

omit [CharZero E] in
lemma one {j : ℝ →+* E} (y : Roots j s r P.pos P.heights)
    (X : Test ℝ) (e f : Edge) :
    run j s r P.pos (P.entry X e f)+run j s (-r) P.pos (P.entry X e f)=
      2*(j (base P X e f)+P.term (RingHom.id ℝ) j s r X e f) := by
  have sq (e : Edge) : r e^2=radius (j (P.h e)) (s+j (P.pos e)):=square
    (k:=RingHom.id ℝ) (i:=j) y e
  have h : s+j (P.pos f)=s+j (P.pos e)+j (P.step e f) :=
    advance P j (RingHom.id ℝ) s e f
  have t:=even_pair (j (P.dot e f)) (j (P.area e f)) (j (X.u e)) (j (X.u f))
    (j (X.x e)) (j (X.x f)) (j (X.Z e f/(P.h e*P.h f))) (y.live e) (y.live f)
    (sq e) (b:=j (P.h f)) (h:=j (P.step e f)) (by rw [←h];exact sq f)
  simp only [Diagram.entry,map_mul,run_C,run_form,from_input,Pi.neg_apply]
  rw [←mul_add,h,t,base,map_mul,Diagram.term,ExitUnits.term,Test.mix]
  simp only [RingHom.id_apply]
  ring

end
end Three.ExitEven
