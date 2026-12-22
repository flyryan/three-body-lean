import ExitLinkReduce

/-! Both cases using the signed doublet equations only when needed. -/
namespace Three.ExitLink
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic ExitIsolated ExitTwin
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}
  {Z : Test K} {b d : ℝ}


def Geometry (P : Diagram) (l e f : Edge) :=
  different P e f ∨ ∃ b d,Linked P l e f b d

theorem linked (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (h : same P.pos P.heights r) (t : ThreeEdges P l e f)
    (v : Geometry P l e f) (m : Closed P k Z l e f)
    (u : pieces P k i D s r Z l e f) : vanishes Z l e f := by
  rcases v with a|⟨b,d,c⟩
  · exact apart p q t a u
  have z:=ExitIsolated.detect p q t.heights t.w0 (Or.inr c.doublet) u.1
  have y:=h e f c.doublet.1 (by
    rw [Diagram.heights,Diagram.heights,c.doublet.2,neg_sq])
  exact ⟨z,reduce p q t c m z y u.2.1⟩

end
end Three.ExitLink
