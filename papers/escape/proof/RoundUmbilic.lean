import RoundThird

/-! The full tangent space has a single principal curvature, computed with a common gauge for its normal. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


theorem uniform : ∃ k : E, ∀ D, Delta g D → principal m g Q N k D := by
  obtain ⟨k,x,y,z⟩ := active v n
  let K := bracket Z F
  let J := bracket Z K
  let G := bracket K J
  have d : Delta g K := v.vertical.br v.flow
  have j : Delta g J := v.vertical.br d
  refine ⟨k,?_⟩
  intro D l
  let W := D ∘ N-k • (D ∘ Q)
  have t : ∀ X, allowed m g Q X → Oval.weight m g W X=0 := by
    intro X h
    obtain ⟨a,b,i⟩ := _root_.Three.Dilation.pair v.toMotion.triangle (narrow_at v)
      v.toMotion.zero v.toMotion.zero_second v.toMotion.tangent v.toMotion.second
      v.active v.toMotion.independent h.2 h.1
    exact perpendicular_pair (by rw [←v.toMotion.direction];exact exchanged n d x l)
      (by rw [←second v];exact exchanged n j y l) i
  have b := orthogonal v t (show Moves g Q (G ∘ Q) from ⟨_,d.br j,rfl⟩)
    (third v) (exchanged n (d.br j) z l)
  intro X h
  have w := b X h
  dsimp only [W] at w
  rwa [minus,Oval.coeff,sub_eq_zero] at w

end
end Three.Round
