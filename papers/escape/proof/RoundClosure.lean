import RoundBracket

/-! The principal directions for one curvature are closed under brackets, with a scalar identity for the curvature derivative. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


omit v in
lemma proportionality (d : Delta g D) (j : Delta g J)
    (p : D ∘ N=k • (D ∘ Q)+a • N) (q : J ∘ N=k • (J ∘ Q)+b • N) :
    (D k-a*k) • (J ∘ Q)=(J k-b*k) • (D ∘ Q) := by
  exact separate n ⟨_,j,rfl⟩ ⟨_,d,rfl⟩
    (exchanged n j (principal_of_eq n q) (d.br j))
    (exchanged n d (principal_of_eq n p) (d.br j))
    (correction d j p q)

theorem closed (d : Delta g D) (j : Delta g J)
    (x : principal m g Q N k D) (y : principal m g Q N k J) :
    principal m g Q N k (bracket D J) := by
  obtain ⟨a,p⟩ := vector v n d x
  obtain ⟨b,q⟩ := vector v n j y
  have t := correction d j p q
  rw [proportionality n d j p q,sub_self,zero_add] at t
  exact principal_of_eq n ((sub_eq_iff_eq_add.mp t).trans (add_comm _ _))

lemma active :
    ∃ k : E, principal m g Q N k (bracket Z F) ∧
    principal m g Q N k (bracket Z (bracket Z F)) ∧
    principal m g Q N k (bracket (bracket Z F) (bracket Z (bracket Z F))) := by
  obtain ⟨k,h⟩ := first v n
  have z : principal m g Q N k Z := by
    intro X x
    rw [vertical v n v.vertical v.fixed,v.fixed,Oval.sym,right_zero,mul_zero]
  have k₁ := v.vertical.br v.flow
  have i := closed v n v.vertical k₁ z h
  exact ⟨k,h,i,closed v n k₁ (v.vertical.br k₁) h i⟩

end
end Three.Round
