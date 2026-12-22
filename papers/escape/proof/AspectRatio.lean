import AspectDual

/-! A constant mass covector with two vanishing projections forces a fixed ratio of squared norms. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


theorem proportional (n : o≠0) (u : Form m g Q o a C) (k : Sphere.Flat o P)
    (w : Oval.weight m g C (rotor o Q)≠0)
    (h : Oval.weight m g C P=0) (j : Oval.weight m g C (rotor o P)=0) :
    ∃ s t, Umbilic.Rigid g s ∧ Umbilic.Rigid g t ∧ (s≠0 ∨ t≠0) ∧
      s*Rigidity.square P .x=t*Rigidity.square P .y := by
  rw [covector] at h j w
  refine ⟨_,_,dual_fixed m u.fixed .x (m.m₁*m.m₂),dual_fixed m u.fixed .y (m.m₂*m.m₃),?_,?_⟩
  · by_cases e : dual m g C .x (m.m₁*m.m₂)=0
    · have b : dual m g C .y (m.m₂*m.m₃)≠0 := fun t => w (by rw [e,t,zero_dot,zero_dot,zero_add])
      exact Or.inr (Umbilic.pos b).ne'
    exact Or.inl (Umbilic.pos e).ne'
  exact balance (Umbilic.pos n).ne' (planar_dual m g u.flat _ _)
    (planar_dual m g u.flat _ _) k.1 k.2 h j

end
end Three.Aspect
