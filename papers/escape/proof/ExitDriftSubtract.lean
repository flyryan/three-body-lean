import ExitPolarFinal

/-! Separate the common translation of the two longitudinal coordinates. -/
namespace Three.ExitDrift
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitGauge ExitPolar
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}


def timePart (a b h c q s : E) :=
  (c*(s+(s+h))+q*(a-b))*size a b h s -
    crossTerm a b h c q s*drift a b h s

omit [CharZero E] in
lemma split (a b h c q u v x y w s : E) (n : a≠0) :
    binary a b h c q u v x y w s =
      numerator a b h c q (v-u) (x/a) y w s + u*timePart a b h c q s := by
  unfold binary numerator timePart drift
  rw [mul_div_cancel₀ _ n]
  ring

end
end Three.ExitDrift
