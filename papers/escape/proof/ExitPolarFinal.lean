import ExitPolarSign

/-! The doubled constant and pair numerator on the product character. -/
namespace Three.ExitPolar
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitAlphabet ExitHermite ExitPair ExitTrace ExitExtra
variable {A B : Type} [CommRing A] [CommRing B]
  {E : Type} [Field E] {s r z : E} {a b h c q u v x y w : E} {d : E → E} {e f : Edge}


theorem even_pair (c q u v x y w : E) (n : r≠0) (o : z≠0)
    (l : r^2=radius a s) (t : z^2=radius b (s+h)) :
    pair a b c q u v x y w (poles s r) (poles (s+h) z) +
    pair a b c q u v x y w (poles s (-r)) (poles (s+h) (-z)) =
      2*(w+binary a b h c q u v x y w s/(r*z)^3) := by
  have m:=merge s (s+h) (shard a b c q u x s (s+h))
    (shard b a c (-q) v y (s+h) s) w n o
  rw [l,t,show radius a s * radius b (s+h) = size a b h s from rfl,pieces] at m
  rw [←m,←even_side a b c q u x s (s+h) n o,←even_side b a c (-q) v y (s+h) s o n,
    ←base s (s+h) w n o]
  unfold pair
  abel

end
end Three.ExitPolar
