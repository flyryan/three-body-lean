import RoundCurvature

/-! A tangent change is a principal direction when its adjusted normal derivative vanishes against every tangent vector. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


def principal (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (k : E) (D : E → E) :=
  ∀ X, Moves g Q X → Oval.weight m g (D ∘ N) X=k*Oval.weight m g (D ∘ Q) X

lemma proportional (x : Sphere.Flat o X) (p : ∀ Y, Moves g Q Y → Oval.weight m g X Y=0) :
    X=Oval.weight m g X Q • N := by
  apply sub_eq_zero.mp
  apply all_zero v (x.diff (flat_scale n.flat _))
  · rw [minus,Oval.coeff,n.one,mul_one,sub_self]
  intro Y y
  rw [minus,Oval.coeff,n.orthogonal _ y,p Y y,mul_zero,sub_zero]

lemma vector (d : Delta g D) (a : principal m g Q N k D) :
    ∃ b : E, D ∘ N=k • (D ∘ Q)+b • N := by
  have h := proportional v n ((flat_change d (v.still d) n.flat).diff
    (flat_scale (moved_flat v (show Moves g Q (D ∘ Q) from ⟨_,d,rfl⟩)) k))
    (fun _ y => by rw [minus,Oval.coeff,a _ y,sub_self])
  exact ⟨_,(sub_eq_iff_eq_add.mp h).trans (add_comm _ _)⟩

omit v [LinearOrder E] [IsStrictOrderedRing E] in
lemma principal_of_eq (e : D ∘ N=k • (D ∘ Q)+b • N) :
    principal m g Q N k D := by
  intro X x
  rw [e,Oval.lin,Oval.coeff,Oval.coeff,n.orthogonal X x,mul_zero,add_zero]

theorem first :
    ∃ k : E, principal m g Q N k (bracket Z F) := by
  obtain ⟨k,b,c⟩ := curvature v n
  refine ⟨k,?_⟩
  let Y := bracket Z F ∘ N-k • (Z ∘ U)
  have z : ∀ X, allowed m g Q X → Oval.weight m g Y X=0 := by
    intro X x
    obtain ⟨l,t,e⟩ := _root_.Three.Dilation.pair v.toMotion.triangle
      (narrow_at v) v.toMotion.zero v.toMotion.zero_second
      v.toMotion.tangent v.toMotion.second v.active v.toMotion.independent x.2 x.1
    exact perpendicular_pair (by dsimp only [Y];rw [minus,Oval.coeff,b,sub_self])
      (by dsimp only [Y];rw [minus,Oval.coeff,c,sub_self]) e
  have j := exchange n (v.vertical.br v.flow) v.flow
  rw [v.q,v.toMotion.direction,initial v n] at j
  have u : Oval.weight m g Y U=0 := by
    dsimp only [Y]
    rw [minus,Oval.coeff,j,Oval.sym m g _ U,v.energy,mul_zero,sub_zero]
  intro X x
  have t := orthogonal v z v.toMotion.velocity v.spinning u X x
  rw [v.toMotion.direction]
  dsimp only [Y] at t
  rw [minus,Oval.coeff,sub_eq_zero] at t
  exact t

end
end Three.Round
