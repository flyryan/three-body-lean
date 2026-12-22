import ExitUnitsFinal

/-! A common normalization of the two shifted inverse-root terms. -/
namespace Three.ExitEqualClock
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitPolar ExitDrift ExitUnits ExitTwin
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}
  {T L H : K}


variable [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem common (p : ExitGauge.Frame R i D s) (d : sep 1 b h) (w : A+B≠0)
    (t : T≠0) (l : L≠0) (z : r^2=size (i T) (i (T*b)) (i (T*h)) s) (o : r≠0)
    (g : made D (
       i A * term i s r T (T*b) (T*h) (L*(-(1+b)/2)) (L*(-h/2)) (T*U) (T*V)
         (T^2*X) (T^2*last b h X Y) (L*(-2*I b h*X/b)) +
       i B * term i s r (-T) (T*b) (T*h) (L*(-(1-b)/2)) (L*(h/2)) (T*H) (T*V)
         (T^2*Y) (T^2*last b h X Y) (L*(2*J b h*Y/b)))) :
    X=0 ∧ Y=0 := by
  have p' : ExitGauge.Frame R i (logD D (i T)) (s / i T) := by
    simpa only [map_zero,add_zero] using p.divide 0 t
  have u:=ExitUnits.convert i s r 1 b h (-(1+b)/2) (-h/2) U V X (last b h X Y)
    (-2*I b h*X/b) L t
  have v:=ExitUnits.convert i s r (-1) b h (-(1-b)/2) (h/2) H V Y (last b h X Y)
    (2*J b h*Y/b) L t
  rw [mul_one] at u
  rw [mul_neg_one] at v
  rw [u,v,mul_left_comm (i A),mul_left_comm (i B),←mul_add] at g
  have y:=g.cancel p.law (p.fix L) ((_root_.map_ne_zero i).mpr l)
  exact tied p' d w (convert_size i t z)
    (div_ne_zero o (pow_ne_zero _ ((_root_.map_ne_zero i).mpr t))) (p.restore t y)

end
end Three.ExitEqualClock
