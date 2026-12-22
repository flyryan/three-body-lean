import ExitTwoTestsExtend

/-! A real criterion for the two extra readings, including coincident squares. -/
namespace Three.ExitTwoTests
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic ExitIsolated ExitTwin ExitLink
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}


def suitable (P : Diagram) (X : Test ℝ) (l e f : Edge) :=
  ExitEven.regular P X ∧ Closed P (RingHom.id ℝ) X l e f

theorem detect (t : ThreeEdges P l e f) (g : Geometry P l e f)
    (a : suitable P X l e f) (b : suitable P Y l e f) (d : distinct X Y l e f) :
    two_more P.pos P.heights (P.read X l e f) (P.read Y l e f) := by
  intro K E R _ _ _ _ _ _ _ _ _ D s i r k p q h A B u
  have m:=ExitIsolate.project p q t.iso h a.1 b.1 t.le t.lf t.ef
    (X:=X) (Y:=Y) (A:=A) (B:=B) u
  exact extend k d A B (linked p q h t g (together k A B a.2 b.2) m)

theorem certificate (t : ThreeEdges P l e f) (g : Geometry P l e f)
    (a : suitable P X l e f) (b : suitable P Y l e f) (d : distinct X Y l e f)
    {p : Fin 3 → Expr} (u : spans l p) :
    ExitVerify.certificate P.pos P.heights (ExitExtra.append p (P.read X l e f)
      (P.read Y l e f)) :=
  ExitExtra.five t.iso u (P.quiet _ _ _ _) (P.quiet _ _ _ _) (detect t g a b d)

end
end Three.ExitTwoTests
