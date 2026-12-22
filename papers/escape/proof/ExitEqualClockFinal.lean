import ExitEqualClockData

/-! Cancellation with the original signed heights and velocity unit. -/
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

theorem raw {P Q : K} (p : ExitGauge.Frame R i D s) (d : sep 1 b h)
    (w : A+B≠0) (l : L≠0) (fit : Fit T L b h c q m n W X Y)
    (f : P= -2*(L*I b h)*X) (e : Q= -2*(L*J b h)*Y)
    (z : r^2=size (i T) (i (T*b)) (i (T*h)) s) (o : r≠0)
    (g : made D (
       i A * term i s r T (T*b) (T*h) c q U V X W (P/(T*(T*b))) +
       i B * term i s r (-T) (T*b) (T*h) m n H V Y W (Q/(-T*(T*b))))) :
    P=0 ∧ Q=0 := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,t⟩:=fit
  have j:=pow_ne_zero 2 t
  have y : T^2*last b h (X/T^2) (Y/T^2)=I b h*X+J b h*Y := by
    unfold last
    field_simp
  have u : X/T^2=0 ∧ Y/T^2=0 := by
    apply common (U:=U/T) (V:=V/T) (H:=H/T) p d w t l z o
    rw [y,mul_div_cancel₀ _ t,mul_div_cancel₀ _ t,mul_div_cancel₀ _ t,
      mul_div_cancel₀ _ j,mul_div_cancel₀ _ j,←(cross X L (I b h) t d.2.1).1,
      ←(cross Y L (J b h) t d.2.1).2,←f,←e]
    exact g
  simp [f,e,(div_eq_zero_iff.mp u.1).resolve_right j,
    (div_eq_zero_iff.mp u.2).resolve_right j]

end
end Three.ExitEqualClock
