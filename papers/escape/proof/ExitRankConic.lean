import ExitLiftFinal

/-! Three squared distances, the time direction and the first perturbation. -/
namespace Three.ExitRank
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane ExitLift
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


def curve (k : ℝ →+* E) (s : E) (a b c : Edge→ℝ) (j : Edge) :=
  s^2*k (a j)+s*k (b j)+k (c j)

def tangent (k : ℝ →+* E) (s : E) (a b : Edge→ℝ) (j : Edge) :=
  2*s*k (a j)+k (b j)

def impact (s : E) (P Q : Edge→E) (j : Edge) := s*P j+Q j

omit [CharZero E] in
lemma normal (k : ℝ →+* E) (s : E) (a b c : Edge→ℝ) (j : Edge) :
    blade (tangent k s a b) (curve k s a b c) j =
      s^2*k (blade a b j)+2*s*k (blade a c j)+k (blade b c j) := by
  cases j <;> simp only [curve,tangent,blade,map_mul,map_sub] <;> ring

omit [CharZero E] in
lemma cubic (k : ℝ →+* E) (s : E) (a b c : Edge→ℝ) (P Q : Edge→E) :
    vol (tangent k s a b) (curve k s a b c) (impact s P Q) =
      s^3*read k (blade a b) P+
      s^2*(2*read k (blade a c) P+read k (blade a b) Q)+
      s*(read k (blade b c) P+2*read k (blade a c) Q)+read k (blade b c) Q := by
  simp only [vol,weigh,normal,impact,ExitLift.read,Function.comp_apply]
  ring

end
end Three.ExitRank
