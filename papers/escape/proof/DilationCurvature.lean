import DilationEuler

/-! A second bracket supplies the derivative needed to stay in the same plane when moving along the force. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}
variable {H : E → E}
namespace Motion
variable (v : Motion m g Q U A F Z)
include v


lemma mixed [IsStrictOrderedRing E] (h : narrow m g Q) (i : Moves g Q Q) :
    Moves g Q (bracket Z F ∘ (Z ∘ U)) := by
  rw [vec]
  exact (holds v.vertical v.fixed v.transported).sub (v.transport h i v.second v.zero_second)

lemma into_force [IsStrictOrderedRing E] (h : narrow m g Q) (i : Moves g Q Q) :
    Moves g Q (bracket Z F ∘ A) := by
  obtain ⟨a,b,l⟩ := v.plane h i (v.acceleration h i) v.force_spin
  exact liftV (v.vertical.br v.flow).law i v.tangent ⟨_,v.vertical.br v.flow,rfl⟩
    (v.mixed h i) l

lemma lift_force [IsStrictOrderedRing E] (h : narrow m g Q) (i : Moves g Q Q)
    (d : Delta g J) (p : J ∘ Q=A) : Moves g Q (J ∘ A) := by
  obtain ⟨a,b,l⟩ := v.plane h i (v.acceleration h i) v.force_spin
  have t : Moves g Q (J ∘ (Z ∘ U)) := by
    have w : J ∘ (Z ∘ U)=bracket J (bracket Z F) ∘ Q+bracket Z F ∘ A := by
      rw [vec J _ Q,v.direction,p,sub_add_cancel]
    rw [w]
    exact Moves.add ⟨_,d.br (v.vertical.br v.flow),rfl⟩ (v.into_force h i)
  exact liftV d.law i v.tangent ⟨_,d,rfl⟩ t l

end Motion

end
end Three.Dilation
