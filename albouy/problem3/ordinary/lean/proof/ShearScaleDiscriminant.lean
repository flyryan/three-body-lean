import ShearScalePositions

/-! A single extra square root of degree at most two suffices for the radial scale. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E}


def rootValue (m : Data) (g : ℝ →+* E) (W R : Idx → E) (t a : E) :=
  a*Oval.weight m g R R*t+Oval.weight m g W R

variable (s₀ : SphereSlice.Locus m g Q N k o W a μ h)
    (u₀ : Shift g Q W R t a h D)
include s₀ u₀

lemma law :
    a*Oval.weight m g R R*t^2+2*Oval.weight m g W R*t=h := by
  have z := s₀.level
  rw [u₀.scale,Oval.coeff,right_coeff,right_coeff] at z
  linear_combination z

lemma radial :
    μ*(t*rootValue m g W R t a)=Oval.weight m g Q Q := by
  have z := s₀.n.norm
  rw [←within_pair m g s₀.axis.axis s₀.axis.plane N,s₀.normal,Oval.coeff,Oval.lin,
    Oval.coeff,u₀.scale,Oval.coeff,right_coeff,right_coeff] at z
  rw [u₀.scale,Oval.coeff,right_coeff,rootValue]
  linear_combination z

lemma live : rootValue m g W R t a≠0 :=
  right_ne_zero_of_mul (right_ne_zero_of_mul ((radial s₀ u₀).trans_ne s₀.n.size.ne'))

lemma discriminant :
    Low u₀.delta.law (rootValue m g W R t a*rootValue m g W R t a) 2 := by
  have v : rootValue m g W R t a*rootValue m g W R t a=
      Oval.weight m g W R*Oval.weight m g W R+a*Oval.weight m g R R*h := by
    unfold rootValue
    linear_combination (a*Oval.weight m g R R)*law s₀ u₀
  rw [v]
  exact ((u₀.offset m).mul (u₀.offset m)).add ((u₀.quadratic m).right u₀.intercept)

end
end Three.ShearScale
