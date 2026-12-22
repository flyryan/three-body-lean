import ExitTableParts

/-! Linearity of the signed numerator in the four variation parameters. -/
namespace Three.ExitTable
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}


omit [CharZero E] in
lemma combine (a b h c q s A B u v x y w U V X Y W : E) :
    binary a b h c q (A*u+B*U) (A*v+B*V) (A*x+B*X) (A*y+B*Y) (A*w+B*W) s =
    A*binary a b h c q u v x y w s+B*binary a b h c q U V X Y W s := by
  unfold binary
  ring

omit [CharZero K] in
lemma mixed (P : Diagram) (k : ℝ →+* K) (X Y : Test ℝ) (A B : K) (e f : Edge) :
    (join k X Y A B).mix P k e f =
      A*k (X.Z e f/(P.h e*P.h f))+B*k (Y.Z e f/(P.h e*P.h f)) := by
  simp only [join,Test.mix,map_div₀,add_div,mul_div_assoc]

end
end Three.ExitTable
