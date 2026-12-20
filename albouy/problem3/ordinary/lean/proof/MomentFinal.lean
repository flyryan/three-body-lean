import MomentBasis

/-! Two moment pairs differ by a conformal change of coefficients. -/
namespace Three.Moment
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


variable (y : Pair m g Q o W R) (p : UnitAxis Q o) (w₀ : W≠0)
include y p w₀

theorem simultaneous (a : Pair m g Q o X Y) :
    ∃ c d : E, X=c • W+d • R ∧ Y=c • R-d • W := by
  obtain ⟨c,d,b⟩ := span y p w₀ a.first
  refine ⟨c,d,b,separate (m:=m) (g:=g) p a.second ((y.second.smul c).sub (y.first.smul d)) ?_⟩
  rw [a.quarter,b,spinSum,spinSub,spinScale,spinScale,spinScale,spinScale,
    cross_sum,cross_scaled,cross_scaled,y.cycle p.axis,y.quarter,smul_neg]
  abel

theorem dual (e : Oval.weight m g W W=Oval.weight m g R R) (z : Oval.weight m g W R=0)
    (a : Vertical o X) :
    (Sphere.spin m g Q W ⋆₃ Sphere.spin m g Q X)*Oval.weight m g W W =
      (Sphere.spin m g Q W ⋆₃ Sphere.spin m g Q W)*Oval.weight m g W X ∧
    (Sphere.spin m g Q R ⋆₃ Sphere.spin m g Q X)*Oval.weight m g W W =
      (Sphere.spin m g Q W ⋆₃ Sphere.spin m g Q W)*Oval.weight m g R X := by
  obtain ⟨c,d,b⟩ := span y p w₀ a
  rw [b,spinSum,spinScale,spinScale,dot_add,dot_add,dot_mul,dot_mul,dot_mul,dot_mul,
    dot_comm (Sphere.spin m g Q R) (Sphere.spin m g Q W),cross_pair y,norm_pair y p.axis,
    right_add,right_add,right_coeff,right_coeff,right_coeff,right_coeff,
    Oval.sym m g R W,z,e]
  constructor <;> ring

end
end Three.Moment
