import ShearScaleMetric

/-! Normalized positions and fixed coefficients have low degree. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {i j₀ : ℕ} {d : Law D}


variable (u₀ : Shift g Q W R t a h D)
include u₀

lemma Shift.real : Bounded u₀.delta.law g 0 := fun i => Low.constant _ (u₀.delta.fixed i)

lemma Shift.intercept : Low u₀.delta.law h 0 := Low.constant _ u₀.level

lemma Shift.base : Bounded u₀.delta.law W 0 := Bounded.constants _ u₀.center

lemma Shift.param : Low u₀.delta.law a 0 := Low.constant _ u₀.coeff

lemma Shift.linear : Bounded u₀.delta.law R 1 := by
  intro i
  cases i with
  | inl j =>
    exact Low.linear _ (h:=Ruler.y R j) (congrFun u₀.along.dx j) (congrFun u₀.along.dy j)
  | inr j =>
    exact Low.linear _ (h:=0) (congrFun u₀.along.dy j) u₀.delta.law.zero

lemma Shift.quadratic (m : Data) :
    Low u₀.delta.law (a*Oval.weight m g R R) 2 :=
  u₀.param.left (u₀.real.mass u₀.linear u₀.linear m)

lemma Shift.offset (m : Data) : Low u₀.delta.law (Oval.weight m g W R) 1 :=
  u₀.real.mass u₀.base u₀.linear m

end
end Three.ShearScale
