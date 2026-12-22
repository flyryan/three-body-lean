import ExitDriftDerivative

/-! The single-pair obstruction for two independently shifted readings. -/
namespace Three.ExitDrift
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitGauge ExitPolar
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}


variable [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem single (p : ExitGauge.Frame R i D s)
    (n : sep a b h ∨ (b= -a ∧ h=0 ∧ a≠0))
    (z : r^2=size (i a) (i b) (i h) s) (o : r≠0)
    (e : made D (binary (i a) (i b) (i h) (i c) (i q) (i U) (i V) (i X) (i Y) (i W) s/r^3)) :
    W=0 := by
  have a₀:=n.elim (fun z=>z.1) (fun z=>z.2.2)
  have t:= e.sub p.law (subtract p a₀ z o c q U V X Y W)
  rw [sub_sub_cancel] at t
  exact p.solo n z o t

end
end Three.ExitDrift
