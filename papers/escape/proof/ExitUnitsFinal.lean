import ExitUnitsRemove

/-! The combined primitive test with all three time shifts retained. -/
namespace Three.ExitUnits
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitPolar ExitDrift
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}
  {T L H : K}


open ExitTwin

variable [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem tied (p : ExitGauge.Frame R i D s) (d : sep 1 b h) (w : A+B≠0)
    (z : r^2=size 1 (i b) (i h) s) (o : r≠0)
    (e : made D
      (i A * term i s r 1 b h (-(1+b)/2) (-h/2) U V X (last b h X Y) (-2*I b h*X/b) +
       i B * term i s r (-1) b h (-(1-b)/2) (h/2) H V Y (last b h X Y) (2*J b h*Y/b))) :
    X=0 ∧ Y=0 := by
  have u := (left p z o U V X Y).mul p.law (p.fix A)
  have v := (right p z o H V X Y).mul p.law (p.fix B)
  have a:=e.sub p.law (u.add p.law v)
  rw [mul_sub,mul_sub,sub_add_sub_comm,sub_sub_cancel,←mul_div_assoc,←mul_div_assoc,←add_div] at a
  exact p.both d w z o a

end
end Three.ExitUnits
