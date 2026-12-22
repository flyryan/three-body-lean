import ForceSplitProduct

/-! Only the planar part of the amended normal contributes. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


lemma projection (s₀ : SphereSlice.Locus m g Q N k o W a μ h)
    (s : ForceValue.Rational m g Q N (Rigidity.pull m g f Q) k)
    (g₀ : InField K g) (q : InField K Q) (l : μ∈K) (b : k∈K) :
    Oval.weight m g (Rigidity.pull m g f Q) (W-a • Q)∈K := by
  have p := s g₀ q b
  have j := s₀.axis.horizontal (Rigidity.horizontal m g f Q)
  rw [minus,Oval.coeff,←within_pair m g s₀.axis.axis j N,s₀.normal,
    Oval.coeff,Oval.lin,Oval.coeff,s₀.coeff.ratio] at p
  apply cancel l s₀.coeff.live
  rw [Oval.sym,minus,Oval.coeff]
  convert p using 1
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma side_scale (t : E) (i : Edge) (R : Idx → E) :
    Axial.B i (t • R)=t • Axial.B i R := Axial.scale t i false R

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma side_sub (i : Edge) (Q W : Idx → E) :
    Axial.B i (Q-W)=Axial.B i Q-Axial.B i W := Axial.sub i false Q W

lemma length (w : Rigidity.Newton m g Q r f) (z : Q=t • R) (n : t≠0) (i : Edge) :
    r i/t*(r i/t)=Rigidity.square R i := by
  have h := w.length i
  rw [z,Rigidity.square,side_scale,mul_dot,dot_mul] at h
  rw [Rigidity.square,div_mul_div_comm]
  apply (div_eq_iff (mul_ne_zero n n)).mpr
  linear_combination -h

end
end Three.ForceSplit
