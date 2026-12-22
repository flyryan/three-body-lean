import ExitPairInput

/-! The denominator identity for an arbitrary shift and two diagonal products. -/
namespace Three.ExitPair
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


set_option maxHeartbeats 550000 in
omit [CharZero K] in
theorem divide (i : K →+* E) (a b h c q m x y w : K) (t : E) :
    size (i a) (i b) (i h) t * change (i a) (i b) (i h) (i c) (i q) (i x) (i w) t -
      drift (i a) (i b) (i h) t * part (i a) (i b) (i h) (i c) (i q) (i x) (i w) t =
    numerator (i a) (i b) (i h) (i c) (i q) (i m) (i x) (i y) (i w) t -
      radius (i a) t*value i t (row a b h c q m x y w) := by
  simp [change,numerator,part,drift,size,radius,crossTerm,value,row]
  ring

end
end Three.ExitPair
