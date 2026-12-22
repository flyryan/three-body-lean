import ExitPolarTerms

/-! One ordered term at opposite signs. -/
namespace Three.ExitPolar
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitAlphabet ExitHermite ExitPair ExitTrace ExitExtra
variable {A B : Type} [CommRing A] [CommRing B]
  {E : Type} [Field E] {s r z : E} {a b h c q u v x y w : E} {d : E → E} {e f : Edge}


lemma even_side (a b c q u x t p : E) (n : r≠0) (o : z≠0) :
    side a b c q u x (poles t r) (poles p z) +
      side a b c q u x (poles t (-r)) (poles p (-z)) =
    2 * shard a b c q u x t p /(r^3*z) := by
  simp [side,poles,shard]
  field_simp
  ring

lemma base (t p w : E) (n : r≠0) (o : z≠0) :
    w*poles t r 1*poles p z 1 + w*poles t (-r) 1*poles p (-z) 1 =
      2*(w + w*t*p/(r*z)) := by
  simp [poles]
  field_simp
  ring

lemma merge (T P A B w : E) (n : r≠0) (o : z≠0) :
    2*A/(r^3*z)+2*B/(z^3*r)+2*(w+w*T*P/(r*z)) =
      2*(w+(A*z^2+B*r^2+w*T*P*(r^2*z^2))/(r*z)^3) := by
  field_simp
  ring

end
end Three.ExitPolar
