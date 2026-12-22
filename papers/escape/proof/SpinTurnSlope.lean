import AxisRoomFinal

/-! A moving vector in the plane normal to a constant vector has variable slope in every fixed basis. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}


lemma in_plane (l : o≠0) (a : e≠0) (u : o ⋆₃ e=0) (v : o ⋆₃ x=0) :
    ∃ b c : E, x=b • e+c • (o ×₃ e) := by
  have s : e ×₃ (o ×₃ e)=(e ⋆₃ e) • o := by
    rw [double_cross,dot_comm e o,u,zero_smul,sub_zero]
  obtain ⟨b,c,j⟩ := Jacobi.span (w:=x) (u:=e) (v:=o ×₃ e)
    (by rw [s,mul_dot,v,mul_zero]) (by rw [s];exact smul_ne_zero (Umbilic.pos a).ne' l)
  exact ⟨b,c,(sub_eq_iff_eq_add.mp (sub_eq_zero.mp j)).trans (add_comm _ _)⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma still (d : Law F) (v : F ∘ y=0) (b : x=c • y) : x ×₃ (F ∘ x)=0 := by
  rw [b,dif_smul d,v,smul_zero,add_zero,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma slope {u' : E} (d : Law F) (p : F ∘ y=0) (q : F ∘ z=0)
    (b : x=c • y+u' • z) (a : x ×₃ (F ∘ x)≠0) :
    ∃ r t : E, F t≠0 ∧ r • x=y+t • z := by
  have n : c≠0 := by
    intro e
    rw [e,zero_smul,zero_add] at b
    exact a (still d q b)
  have s : c⁻¹ • x=y+(c⁻¹*u') • z := by
    rw [b,smul_add,inv_smul_smul₀ n,smul_smul]
  refine ⟨c⁻¹,c⁻¹*u',?_,s⟩
  intro e
  apply a
  apply still (c:=c) d (y:=y+(c⁻¹*u') • z)
  · rw [dif_add d,dif_smul d,p,q,e,zero_smul,smul_zero,add_zero,add_zero]
  rw [←s,smul_inv_smul₀ n]

end
end Three.SpinTurn
