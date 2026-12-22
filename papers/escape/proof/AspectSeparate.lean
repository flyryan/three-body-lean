import AspectRates

/-! Each side ratio can be changed while the other stays fixed. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}
variable (v : Sheet m g Q U A F Z o)
include v


theorem separate (p : Rigidity.Newton m g Q r f) :
    Vary g (r .x/r .z) (r .y/r .z) ∧ Vary g (r .y/r .z) (r .x/r .z) := by
  obtain ⟨x,u,w,h,j⟩ := shift v.axis v.plane.1 v.plane.2 p.triangle
  constructor
  · refine vary v p _ _ (X:=pack x 0) ⟨u,dot_zero _⟩ h rfl ?_
    change (Ruler.x Q+Ruler.y Q) ⋆₃ (x+0)=0
    rwa [add_zero]
  refine vary v p _ _ (X:=pack 0 x) ⟨dot_zero _,u⟩ j rfl ?_
  change (Ruler.x Q+Ruler.y Q) ⋆₃ (0+x)=0
  rwa [zero_add]

end
end Three.Aspect
