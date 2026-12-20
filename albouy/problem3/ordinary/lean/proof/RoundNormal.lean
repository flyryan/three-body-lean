import RoundSpan

/-! Project off the three tangent directions and fix the length of the normal by its pairing against the position. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o)
include v


lemma raw : ∃ P, Moves g Q P ∧ ∀ Y, Moves g Q Y → Oval.weight m g (Q-P) Y=0 := by
  have j : allowed m g Q (Z ∘ U) := ⟨v.toMotion.tangent,v.toMotion.zero⟩
  have l : allowed m g Q (Z ∘ (Z ∘ U)) := ⟨v.toMotion.second,v.toMotion.zero_second⟩
  obtain ⟨a,d⟩ := reject m g v.active Q
  obtain ⟨X,Y,t⟩ := project v.toMotion.triangle (narrow_at v) j l v.active
    v.toMotion.independent d
  obtain ⟨R,H,e⟩ := _root_.Three.Circle.split v.toMotion (narrow_at v)
  have y : Moves g Q R := by
    rw [show R=U-H from eq_sub_of_add_eq e.sum.symm]
    exact v.toMotion.velocity.sub e.tangent.1
  have b : Sphere.spin m g Q R≠0 := by
    have w := v.spinning
    rwa [e.sum,spinSum,e.tangent.2,add_zero] at w
  obtain ⟨c,h⟩ := reject m g (show R≠0 from fun o =>
    b (by rw [o,zeroSpin])) X
  refine ⟨a • (Z ∘ U)+Y+c • R,
    ((j.1.scale _).add t.tangent.1).add (y.scale _),?_⟩
  rw [←sub_sub,←sub_sub,t.sum,add_sub_cancel_right]
  apply orthogonal v _ y b h
  intro V₁ z
  rw [minus,Oval.coeff,t.perpendicular V₁ z,e.perpendicular V₁ z,mul_zero,sub_zero]

theorem obtain_normal : ∃ N, RadialNormal m g Q N o := by
  obtain ⟨P,p,z⟩ := raw v
  have b : Oval.weight m g (Q-P) Q≠0 := by
    have e := (Oval.positive m g (show Q-P≠0 from fun l =>
      v.rigid ((sub_eq_zero.mp l).symm ▸ p))).ne'
    rwa [right_sub,z _ p,sub_zero] at e
  refine ⟨(Oval.weight m g (Q-P) Q)⁻¹ • (Q-P),
    flat_scale (v.plane.diff (moved_flat v p)) _,?_,?_⟩
  · rw [Oval.coeff,inv_mul_cancel₀ b]
  intro Y u
  rw [Oval.coeff,z Y u,mul_zero]

end
end Three.Round
