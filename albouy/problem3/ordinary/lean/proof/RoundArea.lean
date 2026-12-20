import RoundClosure

/-! The two horizontal tangent changes have nonzero mutual angular pairing. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o)
include v


lemma horizontal (x : Sphere.spin m g Q X=0) :
    ∃ a b c : E, X-c • Q=a • (Z ∘ U)+b • (Z ∘ (Z ∘ U)) := by
  obtain ⟨c,t⟩ := modulo_radial v.toMotion v.rigid x
  obtain ⟨a,b,y⟩ := _root_.Three.Dilation.pair v.toMotion.triangle (narrow_at v)
    v.toMotion.zero v.toMotion.zero_second v.toMotion.tangent v.toMotion.second
    v.active v.toMotion.independent t.2 t.1
  exact ⟨a,b,c,y⟩

lemma degeneracy (k : Sphere.spin m g (Z ∘ U) (Z ∘ (Z ∘ U))=0)
    (x : Sphere.spin m g Q X=0) : Sphere.spin m g (Z ∘ U) X=0 := by
  obtain ⟨a,b,c,y⟩ := horizontal v x
  rw [sub_eq_iff_eq_add.mp y,spinSum,spinSum,spinScale,spinScale,spinScale,
    radial_spin,k,spin_flip m g (Z ∘ U) Q,v.toMotion.zero,neg_zero,smul_zero,
    smul_zero,smul_zero,add_zero,add_zero]

theorem area_pair : Sphere.spin m g (Z ∘ U) (Z ∘ (Z ∘ U))≠0 := by
  intro k
  obtain ⟨a,t⟩ := reject m g (live v.toMotion.triangle) (Z ∘ U)
  have b := (Oval.sym m g Q _).trans t
  have y := degeneracy v k (show Sphere.spin m g Q (rotor o (Z ∘ U-a • Q))=0 by
    rw [spin_rotor m g v.plane,b,zero_smul])
  rw [spin_rotor m g (moved_flat v v.toMotion.tangent)] at y
  have r := (smul_eq_zero.mp y).resolve_right v.axis
  have h := (Oval.positive m g (sub_ne_zero.mpr (v.toMotion.nonradial a))).ne'
  rw [minus,Oval.coeff,b,r,mul_zero,sub_zero] at h
  exact h rfl

end
end Three.Round
