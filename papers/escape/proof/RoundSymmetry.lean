import RoundNormal

/-! The derivative of the normalized normal is symmetric on position changes and kills every vertical derivation. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


omit v [LinearOrder E] [IsStrictOrderedRing E] in
lemma radial (d : Delta g D) : Oval.weight m g (D ∘ N) Q=0 := by
  have t := congrArg D n.one
  rw [metric_rate m d,n.orthogonal _ ⟨_,d,rfl⟩,add_zero,
    show D 1=0 by simpa only [map_one] using d.fixed 1] at t
  exact t

omit v [LinearOrder E] [IsStrictOrderedRing E] in
lemma exchange (d : Delta g D) (i : Delta g J) :
    Oval.weight m g (D ∘ N) (J ∘ Q)=Oval.weight m g (J ∘ N) (D ∘ Q) := by
  have p := congrArg D (n.orthogonal _ ⟨_,i,rfl⟩)
  have q := congrArg J (n.orthogonal _ ⟨_,d,rfl⟩)
  have k := n.orthogonal _ (show Moves g Q (bracket D J ∘ Q) from ⟨_,d.br i,rfl⟩)
  rw [vec,right_sub] at k
  rw [metric_rate m d,d.law.zero] at p
  rw [metric_rate m i,i.law.zero] at q
  linear_combination p-q-k

lemma vertical (d : Delta g D) (e : D ∘ Q=0) : D ∘ N=0 := by
  apply all_zero v (flat_change d (v.still d) n.flat) (radial n d)
  rintro _ ⟨J,i,rfl⟩
  rw [exchange n d i,e,right_zero]

lemma station (d : Delta g D) (z : Delta g J) (a : J ∘ Q=0) :
    bracket J D ∘ N=J ∘ (D ∘ N) ∧ bracket J D ∘ Q=J ∘ (D ∘ Q) := by
  rw [vec,vec,vertical v n z a,a,zeroV d.law,sub_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end
end Three.Round
