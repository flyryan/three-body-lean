import ExitEqualClockCommon

/-! The normalized Euclidean constraints in the original units. -/
namespace Three.ExitEqualClock
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitPolar ExitDrift ExitUnits ExitTwin
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}
  {T L H : K}


structure Fit (T L b h c q m n W X Y : K) : Prop where
  first : c=L*(-(1+b)/2)
  second : q=L*(-h/2)
  third : m=L*(-(1-b)/2)
  fourth : n=L*(h/2)
  sum : W=I b h*X + J b h*Y
  time : T≠0

omit [CharZero K] in
lemma Fit.mapped {F : Type} [Field F] (z : Fit T L b h c q m n W X Y) (k : K →+* F) :
    Fit (k T) (k L) (k b) (k h) (k c) (k q) (k m) (k n) (k W) (k X) (k Y) := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,t⟩:=z
  constructor <;> simp [I,J,t,map_ofNat]

omit [CharZero K] in
lemma cross (x y t : K) (d : T≠0) (b₀ : b≠0) :
    (-2*(y*t)*x)/(T*(T*b)) = y*(-2*t*(x/T^2)/b) ∧
    (-2*(y*t)*x)/(-T*(T*b)) = y*(2*t*(x/T^2)/b) := by
  constructor <;> field_simp

end
end Three.ExitEqualClock
