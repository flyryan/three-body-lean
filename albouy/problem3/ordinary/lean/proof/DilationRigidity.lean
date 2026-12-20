import DilationCurvature

/-! Only an equal-partner shape survives in a radially invariant position family missing a horizontal direction. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}
variable {H : E → E}
variable [IsStrictOrderedRing E]
namespace Motion
variable (v : Motion m g Q U A F Z)
include v


lemma transverse : Rigidity.transverse m g Q :=
  ⟨_,(v.vertical.br v.flow).law,by rw [v.direction,v.zero],
    fun a => by rw [v.direction];exact v.nonradial a⟩

lemma not_central (a : E) : A≠a • Q := by
  intro k
  obtain ⟨_,_,j,rfl⟩ := v.force
  obtain ⟨K,l,e,r⟩ := v.transverse
  obtain ⟨c,q⟩ := j.common_length (scalar_force j.triangle k) l rfl e
  exact r c q

theorem auxiliary (h : narrow m g Q) (i : Moves g Q Q) :
    ∃ J, Delta g J ∧ J ∘ Q=A ∧ Rigidity.closed Q A J := by
  obtain ⟨J,d,p⟩ := v.acceleration h i
  have z : Sphere.spin m g Q (J ∘ A)=0 :=
    spin_next d v.force_spin (by rw [p,radial_spin])
  exact ⟨J,d,p,pair v.triangle h (radial_spin _ _ _) v.force_spin i ⟨_,d,p⟩
    (live v.triangle) v.not_central z (v.lift_force h i d p)⟩

theorem symmetric (h : narrow m g Q) (i : Moves g Q Q)
    (j : Rigidity.Newton m g Q r f) (p : A=Rigidity.pull m g f Q) :
    Rigidity.symmetry m r := by
  obtain ⟨J,d,y,w⟩ := v.auxiliary h i
  rw [p] at w
  exact (j.isosceles_iff d (y.trans p) v.transverse).mp w

end Motion

end
end Three.Dilation
