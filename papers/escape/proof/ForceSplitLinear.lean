import ForceSplitPair

/-! The vanishing terms reduce to three orthogonality equations. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


variable (s : DataSet m g Q N W R k o a μ h r f D K)
include s

lemma DataSet.zero :
    a=0 ∧ Axial.B .x W ⋆₃ Axial.B .x R=0 ∧ Axial.B .z W ⋆₃ Axial.B .z R=0 := by
  have i := s.edge .x (mul_pos m.h₁ m.h₂).ne' s.two.1
  have j := s.edge .z (mul_pos m.h₁ m.h₃).ne' s.two.2
  have p := (s.shear.base.side .x).dot (s.shear.linear.side .x)
  have q := (s.shear.base.side .z).dot (s.shear.linear.side .z)
  have t := ShearPrime.vanish s.shear.along p q (by
    rw [i,j]
    change a*r .y*Rigidity.square R .x*Rigidity.square R .z=
      a*r .y*Rigidity.square R .z*Rigidity.square R .x
    ring)
  have n : Rigidity.square R .x≠0 := by
    rw [←length s.gravity s.shear.scale s.shear.live .x]
    have d := div_ne_zero (s.gravity.positive .x).ne' s.shear.live
    exact mul_ne_zero d d
  have e := i.symm.trans t.1
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right n)).resolve_right s.shear.live,t⟩

omit s [LinearOrder E] [IsStrictOrderedRing E] in
lemma remaining (d : Law D) (dx : D ∘ Ruler.x R=Ruler.y R)
    (dy : D ∘ Ruler.y R=0) (v : D ∘ W=0)
    (i : Ruler.x W ⋆₃ Ruler.x R=0)
    (j : (Ruler.x W+Ruler.y W) ⋆₃ (Ruler.x R+Ruler.y R)=0) :
    Ruler.y W ⋆₃ Ruler.y R=0 := by
  have z : D ∘ Ruler.x W=0 := by
    change Ruler.x (D ∘ W)=0
    rw [v];rfl
  have y : D ∘ Ruler.y W=0 := by
    change Ruler.y (D ∘ W)=0
    rw [v];rfl
  have p := congrArg D i
  have q := congrArg D j
  rw [dif_dot d,z,zero_dot,dx,d.zero,zero_add] at p
  rw [dif_dot d,dif_add d,dif_add d,z,y,zero_add,zero_dot,zero_add,dx,dy,add_zero,
    add_dot,p,zero_add,d.zero] at q
  exact q

end
end Three.ForceSplit
