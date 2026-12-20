import AspectPlanar

/-! The constant two-component covector in ordinary edge coordinates. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


def dual (m : Data) (g : ℝ →+* E) (C : Idx → E) (i : Edge) (b : ℝ) :=
  g b • B i C+g (m.m₁*m.m₃) • B .z C

lemma covector (m : Data) (g : ℝ →+* E) (C X : Idx → E) :
    Oval.weight m g C X=dual m g C .x (m.m₁*m.m₂) ⋆₃ Ruler.x X+
      dual m g C .y (m.m₂*m.m₃) ⋆₃ Ruler.y X := by
  rw [Oval.weight,show B .z X=Ruler.x X+Ruler.y X from rfl,dot_add,
    show B .x X=Ruler.x X from rfl,show B .y X=Ruler.y X from rfl]
  simp only [dual,add_dot,mul_dot]
  ring

lemma planar_dual (m : Data) (g : ℝ →+* E) (k : Sphere.Flat o C) (i : Edge) (b : ℝ) :
    o ⋆₃ dual m g C i b=0 := by
  rw [dual,dot_add,dot_mul,dot_mul,k.side,k.side,mul_zero,mul_zero,zero_add]

lemma dual_fixed (m : Data) (j : Round.constantPair g C) (i : Edge) (b : ℝ) :
    Umbilic.Rigid g (dual m g C i b ⋆₃ dual m g C i b) := by
  intro D d
  have k (s : Edge) : D ∘ B s C=0 := by
    rw [Stretch.diffB d.law,j d]
    cases s <;> simp [B,sides,Function.comp_def,Pi.zero_def]
  have q : D ∘ dual m g C i b=0 := by
    rw [dual,dif_add d.law,dif_smul d.law,dif_smul d.law,k,k,d.fixed,d.fixed]
    simp
  exact applied d.law q q

end
end Three.Aspect
