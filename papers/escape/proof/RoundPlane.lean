import ScaleBoundFinal

/-! A planar family at fixed nonzero angular momentum, missing the infinitesimal dilation. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}


section
variable [LinearOrder E] [IsStrictOrderedRing E]
structure Sheet (m : Data) (g : ℝ →+* E) (Q U A : Idx → E) (F Z : E → E)
    (o : V E) : Prop extends Three.Dilation.Motion m g Q U A F Z where
  plane : Sphere.Flat o Q
  axis : o≠0
  still : ∀ {D}, Delta g D → D ∘ o=0
  spinning : Sphere.spin m g Q U≠0
  rigid : ¬Moves g Q Q

end

structure RadialNormal (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E) : Prop where
  flat : Sphere.Flat o N
  one : Oval.weight m g N Q=1
  orthogonal : ∀ X, Moves g Q X → Oval.weight m g N X=0

lemma flat_scale (x : Sphere.Flat o X) (a : E) : Sphere.Flat o (a • X) := by
  have k (u : V E) (w : o ⋆₃ u=0) : o ⋆₃ (a • u)=0 := by rw [dot_mul,w,mul_zero]
  exact ⟨k _ x.1,k _ x.2⟩

lemma flat_change (d : Delta g D) (a : D ∘ o=0) (x : Sphere.Flat o X) :
    Sphere.Flat o (D ∘ X) := by
  have z (u : V E) (k : o ⋆₃ u=0) : o ⋆₃ (D ∘ u)=0 := by
    have h := congrArg D k
    rw [dif_dot d.law,a,zero_dot,zero_add,d.law.zero] at h
    exact h
  exact ⟨z _ x.1,z _ x.2⟩

lemma right_sub (m : Data) (g : ℝ →+* E) (X Y W : Idx → E) :
    Oval.weight m g X (Y-W)=Oval.weight m g X Y-Oval.weight m g X W := by
  rw [Oval.sym,minus,Oval.sym m g Y,Oval.sym m g W]

lemma right_coeff (m : Data) (g : ℝ →+* E) (X Y : Idx → E) (a : E) :
    Oval.weight m g X (a • Y)=a*Oval.weight m g X Y := by
  rw [Oval.sym,Oval.coeff,Oval.sym m g Y]

lemma right_zero (m : Data) (g : ℝ →+* E) (X : Idx → E) :
    Oval.weight m g X 0=0 := by
  rw [←zero_smul E X,right_coeff,zero_mul]

end
end Three.Round
