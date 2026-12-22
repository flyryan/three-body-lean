import RoundModel

/-! Every missing dilation with planar nonzero spin and a vertical velocity variation gives a flat or spherical equation. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


lemma model (c : a=0 ∨ a=1) (x : Sphere.Flat o C) (y : constantPair g C)
    (l : b≠0) (h : a • Q+C=b • N) : Form m g Q o a C := by
  refine ⟨c,x,y,?_,?_⟩
  · rw [h,Oval.coeff,n.one,mul_one]
    exact l
  intro Y
  rw [h,Oval.coeff,mul_eq_zero,or_iff_right l]
  constructor
  · exact fun j => ⟨moved_flat v j,n.orthogonal _ j⟩
  rintro ⟨j,i⟩
  obtain ⟨t,g⟩ := reduce v j
  have k := n.orthogonal _ g
  rw [right_sub,right_coeff,i,n.one,mul_one,zero_sub,neg_eq_zero] at k
  rwa [k,zero_smul,sub_zero] at g

theorem classify : ∃ a : E, ∃ C, Form m g Q o a C := by
  obtain ⟨k,u⟩ := uniform v n
  by_cases e : k=0
  · have g : constantPair g N := by
      intro D d
      have i := radial n d
      obtain ⟨b,y⟩ := vector v n d (u D d)
      rw [e,zero_smul,zero_add] at y
      rw [y,Oval.coeff,n.one,mul_one] at i
      rw [y,i,zero_smul]
    exact ⟨0,N,model v n (.inl rfl) n.flat g one_ne_zero (by
      rw [zero_smul,zero_add,one_smul])⟩
  have j : Q+(k⁻¹ • N-Q)=k⁻¹ • N := by abel
  exact ⟨1,k⁻¹ • N-Q,model v n (.inr rfl) ((flat_scale n.flat _).diff v.plane)
    (fun {_} d => constant v n u d e) (inv_ne_zero e) (by rw [one_smul,j])⟩

omit n in
theorem profile : ∃ a : E, ∃ C, Form m g Q o a C := by
  obtain ⟨N,j⟩ := obtain_normal v
  exact classify v j

end
end Three.Round
