import ExitUnitsConvert

/-! Subtracting the independent translation terms from both pieces. -/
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

omit [CharZero K] in
lemma left (p : ExitGauge.Frame R i D s)
    (z : r^2=size 1 (i b) (i h) s) (o : r≠0) (U V X Y : K) :
    made D (term i s r 1 b h (-(1+b)/2) (-h/2) U V X (last b h X Y) (-2*I b h*X/b) -
      part₁ (i b) (i h) (i (V-U)) (i X) (i Y) s / r^3) := by
  have v : (1:K)≠0 := one_ne_zero
  have u:=subtract p v (b:=b) (h:=h) (by rw [map_one]; exact z) o
    (-(1+b)/2) (-h/2) U V X (last b h X Y) (-2*I b h*X/b)
  simpa only [term,part₁,last,I,J,map_one,map_add,map_div₀,map_sub,map_mul,map_pow,map_neg,
    map_ofNat,div_one] using u

omit [CharZero K] in
lemma right (p : ExitGauge.Frame R i D s)
    (z : r^2=size 1 (i b) (i h) s) (o : r≠0) (U V X Y : K) :
    made D (term i s r (-1) b h (-(1-b)/2) (h/2) U V Y (last b h X Y) (2*J b h*Y/b) -
      part₂ (i b) (i h) (i (V-U)) (i X) (i Y) s / r^3) := by
  have v : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have u:=subtract p v (b:=b) (h:=h)
    (by simpa only [size,radius,map_neg,map_one,neg_sq] using z) o
    (-(1-b)/2) (h/2) U V Y (last b h X Y) (2*J b h*Y/b)
  simpa only [term,part₂,last,I,J,map_one,map_add,map_div₀,map_sub,map_mul,map_pow,map_neg,
    map_ofNat,div_neg,div_one] using u

end
end Three.ExitUnits
