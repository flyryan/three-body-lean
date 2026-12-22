import ExitExtraLift

/-! A test of just two primitives after the first three pulse rows. -/
namespace Three.ExitExtra
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse ExitSeries ExitVerify
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {p : Fin 3 → Expr} {u w : Expr}


def two_more (a b : Edge→ℝ) (u w : Expr) : Prop :=
  ∀ {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
    [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
    {D : E → E} {s : E} {i : K →+* E} {r : Edge → E} {k : ℝ →+* K},
    ExitGauge.Frame R i D s → Roots (i.comp k) s r a b → same a b r →
    ∀ A B : K,made D (i A*run (i.comp k) s r a u+i B*run (i.comp k) s r a w) →
      A=0 ∧ B=0

theorem five (o : isolated l a) (r : spans l p) (u₀ : quiet u) (w₀ : quiet w)
    (e : two_more a b u w) : certificate a b (append p u w) := by
  intro K E R _ _ _ _ _ _ _ _ _ D s i t k g y h c z
  obtain ⟨n,v,f⟩:=cut (k:=k) r u₀ w₀ c (fun _ _ l j=>pulse_zero _ g y o h c z l j)
  have m:=e g y h (c (some 2)) (c (some 3)) (by
    simpa [append,Three.Radial.cons,Fintype.sum_option,Fin.sum_univ_succ,n,v,f] using z)
  rintro (_|j)
  · exact n
  fin_cases j
  · exact v
  · exact f
  · exact m.1
  · exact m.2

end
end Three.ExitExtra
