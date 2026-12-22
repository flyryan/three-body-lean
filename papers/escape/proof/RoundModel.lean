import RoundRate

/-! An exact flat or spherical equation for the hypersurface at the generic point. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}


def constantPair (g : ℝ →+* E) (C : Idx → E) : Prop := ∀ {D}, Delta g D → D ∘ C=0

structure Form (m : Data) (g : ℝ →+* E) (Q : Idx → E) (o : V E) (a : E)
    (C : Idx → E) : Prop where
  kind : a=0 ∨ a=1
  flat : Sphere.Flat o C
  fixed : constantPair g C
  offset : Oval.weight m g (a • Q+C) Q≠0
  tangents : ∀ Y, Moves g Q Y ↔ Sphere.Flat o Y ∧ Oval.weight m g (a • Q+C) Y=0

lemma Form.scalar (w : Form m g Q o a C) (d : Law D) : D a=0 := by
  rcases w.kind with rfl|rfl
  · exact d.zero
  exact d.one

lemma Form.intercept (w : Form m g Q o a C) :
    Umbilic.Rigid g (a*Oval.weight m g Q Q+2*Oval.weight m g C Q) := by
  intro D d
  have t := ((w.tangents _).mp ⟨_,d,rfl⟩).2
  rw [Oval.lin,Oval.coeff] at t
  rw [d.law.add,prodD d.law,w.scalar d.law,metric_rate m d,prodD d.law,
    show D 2=0 by simpa only [map_ofNat] using d.fixed 2,
    metric_rate m d,w.fixed d,Oval.sym m g 0,right_zero,Oval.sym m g (D ∘ Q) Q]
  linear_combination 2*t

end
end Three.Round
