import ForceSplitEdge

/-! The force restriction forces both scalar coefficients to vanish. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


variable (s : DataSet m g Q N W R k o a μ h r f D K)
include s


lemma DataSet.squared (i : Edge) :
    r i/r .y*(r i/r .y)∈K := by
  rw [length s.gravity s.shear.scale s.shear.live i]
  have p := s.shear.linear.mem.side i
  exact s.ext.base (p.dot p)

lemma DataSet.two :
    coeff m g Q W a (r .y) .x (m.m₁*m.m₂)=0 ∧
    coeff m g Q W a (r .y) .z (m.m₁*m.m₃)=0 := by
  have x₁ := s.component .x (m.m₁*m.m₂)
  have z₁ := s.component .z (m.m₁*m.m₃)
  have j := split x₁ z₁ (s.squared .x) (s.squared .z) s.sum (by
    rw [length s.gravity s.shear.scale s.shear.live,
      length s.gravity s.shear.scale s.shear.live]
    exact s.ext.product)
  have b : K=ShearPrime.field s.shear.delta.law := by
    apply s.ext.revert
    rcases j with j|j
    · exact s.return_scale .x (mul_pos m.h₁ m.h₂).ne' j
    exact s.return_scale .z (mul_pos m.h₁ m.h₃).ne' j
  refine both x₁ z₁ ?_ ?_ s.sum j
  · rw [length s.gravity s.shear.scale s.shear.live,b]
    exact s.shear.along.single
  rw [length s.gravity s.shear.scale s.shear.live,b]
  exact s.shear.along.shift.single

end
end Three.ForceSplit
