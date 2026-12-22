import ExitIsolatedSquares

/-! A single weighted summand determines its mixed product. -/
namespace Three.ExitIsolated
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}
  {Z : Test K}


theorem detect (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (a : ∀ m,P.h m≠0) (w : P.wt e f≠0) (d : different P e f ∨ tied P e f)
    (m : made D (P.term k i s r Z e f)) : Z.Z e f=0 := by
  have w₀:=(map_ne_zero i).mpr ((map_ne_zero k).mpr w)
  rw [Diagram.term] at m
  have v:=m.cancel p.law (p.fix _) w₀
  rw [ExitUnits.term] at v
  have u:=ExitDrift.single (p.translate (k (P.pos e))) (units k a d) (double q e f)
    (mul_ne_zero (q.live e) (q.live f)) v
  exact (div_eq_zero_iff.mp u).resolve_right ((map_ne_zero k).mpr (mul_ne_zero (a e) (a f)))

end
end Three.ExitIsolated
