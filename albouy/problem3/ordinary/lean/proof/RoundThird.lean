import RoundArea

/-! The commutator of the two horizontal changes supplies a third, nonhorizontal tangent direction. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o)
include v


omit [IsStrictOrderedRing E] in
lemma second : bracket Z (bracket Z F) ∘ Q=Z ∘ (Z ∘ U) := by
  rw [vec,v.toMotion.direction,v.fixed,zeroV (v.vertical.br v.flow).law,sub_zero]

lemma spin_comm (d : Delta g D) (j : Delta g J)
    (x : D ∘ Q=Z ∘ U) (y : J ∘ Q=Z ∘ (Z ∘ U)) :
    Sphere.spin m g Q (bracket D J ∘ Q)≠0 := by
  intro k
  have p : Sphere.spin m g Q (J ∘ Q)=0 := by rw [y,v.toMotion.zero_second]
  have q : Sphere.spin m g Q (D ∘ Q)=0 := by rw [x,v.toMotion.zero]
  have a := congrArg (fun W => D ∘ W) p
  have b := congrArg (fun W => J ∘ W) q
  rw [spin_rate m d,show D ∘ (0:V E)=0 from funext fun _ => d.law.zero] at a
  rw [spin_rate m j,show J ∘ (0:V E)=0 from funext fun _ => j.law.zero] at b
  rw [vec,spinSub,sub_eq_zero] at k
  rw [k,add_eq_zero_iff_eq_neg] at a
  rw [spin_flip m g (J ∘ Q),add_eq_zero_iff_eq_neg,←a] at b
  apply area_pair v
  rw [←y,←x]
  funext i
  have z := congrFun b i
  rw [Pi.neg_apply] at z
  rw [Pi.zero_apply]
  linarith

theorem third :
    Sphere.spin m g Q (bracket (bracket Z F) (bracket Z (bracket Z F)) ∘ Q)≠0 :=
  spin_comm v (v.vertical.br v.flow) (v.vertical.br (v.vertical.br v.flow))
    v.toMotion.direction (second v)

end
end Three.Round
