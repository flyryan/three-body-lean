import ForceSplitWeight

/-! Project the force, remove the second side and isolate the two radical terms. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


structure DataSet (m : Data) (g : ℝ →+* E) (Q N W R : Idx → E)
    (k : E) (o : V E) (a μ h : E) (r f : Edge → E) (D : E → E) (K : Subfield E) : Prop where
  locus : SphereSlice.Locus m g Q N k o W a μ h
  gravity : Rigidity.Newton m g Q r f
  force : ForceValue.Rational m g Q N (Rigidity.pull m g f Q) k
  shear : ShearScale.Shift g Q W R (r .y) a h D
  ext : ShearScale.Extension K shear.delta.law R Q (r .y) a μ k

variable (s : DataSet m g Q N W R k o a μ h r f D K)
include s

omit [IsStrictOrderedRing E] in
lemma DataSet.real : InField K g := fun i => s.ext.base (s.shear.real.mem i)
omit [IsStrictOrderedRing E] in
lemma DataSet.center : InField K W := fun i => s.ext.base (s.shear.base.mem i)
omit [IsStrictOrderedRing E] in
lemma DataSet.kind : a∈K := s.ext.base s.shear.param.mem

omit [IsStrictOrderedRing E] in
lemma DataSet.component (i : Edge) (c : ℝ) : coeff m g Q W a (r .y) i c∈K :=
  mem s.real s.ext.pos s.center s.kind s.ext.ell _ _ _

lemma DataSet.sum :
    coeff m g Q W a (r .y) .x (m.m₁*m.m₂)*(r .x/r .y)+
    coeff m g Q W a (r .y) .z (m.m₁*m.m₃)*(r .z/r .y)∈K := by
  have v := projection s.locus s.force s.real s.ext.pos s.ext.coeff s.ext.curv
  rw [Rigidity.pairing] at v
  have t := cancel (K.neg_mem (s.real m.mass))
    (neg_ne_zero.mpr ((map_ne_zero_iff g g.injective).mpr m.mass_pos.ne')) v
  rw [contribution s.gravity s.shear.live,contribution s.gravity s.shear.live,
    contribution s.gravity s.shear.live,div_self s.shear.live,mul_one] at t
  have z := K.sub_mem t (s.component .y (m.m₂*m.m₃))
  convert z using 1
  ring

end
end Three.ForceSplit
