import ExitDriftFinal

/-! The signed product term and its multiplier under changes of units. -/
namespace Three.ExitUnits
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitPolar ExitDrift
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}
  {T L H : K}


def term (i : K →+* E) (s r : E) (a b h c q U V X Y W : K) :=
  binary (i a) (i b) (i h) (i c) (i q) (i U) (i V) (i X) (i Y) (i W) s / r^3

omit [CharZero E] in
lemma size_scale (k a b h s : E) :
    size (k*a) (k*b) (k*h) (k*s)=k^4*size a b h s := by
  unfold size radius
  ring

omit [CharZero E] in
lemma dot_scale (k L a b h c q s : E) :
    crossTerm (k*a) (k*b) (k*h) (L*c) (L*q) (k*s)=L*k^2*crossTerm a b h c q s := by
  unfold crossTerm
  ring

omit [CharZero E] in
lemma binary_scale (k L a b h c q u v x y w s : E) :
    binary (k*a) (k*b) (k*h) (L*c) (L*q) (k*u) (k*v) (k^2*x) (k^2*y) (L*w) (k*s)=
      L*k^6*binary a b h c q u v x y w s := by
  rw [binary,binary,size_scale,dot_scale]
  simp only [radius]
  ring

end
end Three.ExitUnits
