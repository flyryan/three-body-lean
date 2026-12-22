import ForceSplitTwo

/-! One vanished term recovers the scale in the smaller field. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


variable (s : DataSet m g Q N W R k o a μ h r f D K)
include s


lemma DataSet.edge (i : Edge) (j : c≠0)
    (z : coeff m g Q W a (r .y) i c=0) :
    Axial.B i W ⋆₃ Axial.B i R=a*(r .y)*Rigidity.square R i := by
  have e := coefficient_zero s.gravity s.shear.live j z
  rw [side_sub,side_scale,s.shear.scale,side_scale,dot_sub,dot_mul,
    mul_dot,mul_dot,dot_mul,dot_comm (Axial.B i R) (Axial.B i W)] at e
  rw [Rigidity.square]
  apply mul_left_cancel₀ s.shear.live
  linear_combination e

lemma DataSet.return_scale (i : Edge) (j : c≠0)
    (z : coeff m g Q W a (r .y) i c=0) : r .y∈ShearPrime.field s.shear.delta.law := by
  rcases s.locus.coeff.cases with l|l
  · exact s.ext.flat l.1
  have e := s.edge i j z
  rw [l.1,one_mul] at e
  let H := ShearPrime.field s.shear.delta.law
  have p := s.shear.linear.mem.side i
  have n : Rigidity.square R i≠0 := by
    rw [←length s.gravity s.shear.scale s.shear.live i]
    have d := div_ne_zero (s.gravity.positive i).ne' s.shear.live
    exact mul_ne_zero d d
  have b : Rigidity.square R i∈H := p.dot p
  apply cancel b n
  rw [mul_comm,←e]
  exact (s.shear.base.mem.side i).dot p

end
end Three.ForceSplit
