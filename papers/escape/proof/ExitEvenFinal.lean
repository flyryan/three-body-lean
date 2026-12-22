import ExitEvenDiagonal

/-! The even part of every six-term table, allowing coincident quadratics. -/
namespace Three.ExitEven
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}


def constant (P : Diagram) (X : Test ℝ) (l e f : Edge) :=
  2*(base P X l l + base P X e e + base P X f f) +
    (base P X e f + (base P X e l + base P X f l))

omit [CharZero E] in
theorem all {j : ℝ →+* E} (y : Roots j s r P.pos P.heights) (v : regular P X)
    (l e f : Edge) :
    run j s r P.pos (P.read X l e f)+run j s (-r) P.pos (P.read X l e f)=
      2*(j (constant P X l e f)+P.pairs (RingHom.id ℝ) j s r X l e f) := by
  have t (m n : Edge) := one y X m n
  have d (m : Edge) := t m m
  have δ (m : Edge) :
      run j s r P.pos (P.entry X m m)+run j s (-r) P.pos (P.entry X m m)=
      2*(j (base P X m m)+j (base P X m m)) := by
    rw [d,same_edge y v]
  simp only [constant,Diagram.read,Diagram.pairs,map_mul,map_add,map_ofNat]
  linear_combination δ l+δ e+δ f+t e f+t e l+t f l

end
end Three.ExitEven
