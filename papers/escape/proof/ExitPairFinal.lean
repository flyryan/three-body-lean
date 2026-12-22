import ExitPairReduce

/-! A single nontrivial character forces a zero mixed product. -/
namespace Three.ExitPair
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


theorem required [IsAlgClosed K] (p : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (n : sep a b h)
    (e : integrates j D s (i a) (i b) (i h)
      (numerator (i a) (i b) (i h) (i c) (i q) (i m) (i x) (i y) (i w) s)) : w=0 := by
  have r := (reduction p l d f a b h c q m x y w).needed p l d f n e
  have t:=ExitHermite.cancel r
  rw [projection] at t
  have y := (mul_ne_zero_iff.mp n.2.2).1
  exact (mul_eq_zero.mp t).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero n.1 (pow_ne_zero 2 n.2.1))) y)

end
end Three.ExitPair
