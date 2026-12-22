import ExitSheetFinal

/-! A derivative test that may use every place of the radical field. -/
namespace Three.ExitVerify
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitLift ExitAlphabet ExitPulse ExitRate ExitFour
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge} {a b : Edge→ℝ}


def certificate (a b : Edge → ℝ) (p : ι → Expr) : Prop :=
  ∀ {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
    [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
    {D : E → E} {s : E} {i : K →+* E} {r : Edge → E} {k : ℝ →+* K},
    ExitGauge.Frame R i D s → Roots (i.comp k) s r a b → same a b r →
    ∀ c : ι → K, ExitTrace.made D (∑ e,i (c e)*run (i.comp k) s r a (p e)) → ∀ e,c e=0

theorem bySigns (o : isolated l a) (u : spans l p) : certificate a b p := by
  intro K E R _ _ _ _ _ _ _ _ _ D s i r k g w z c y
  obtain ⟨j,m,d⟩:=g.base
  obtain ⟨x,h⟩:=y
  exact ExitFour.finite d m g.law g.step g.fix w o z u c h

end
end Three.ExitVerify
