import MixedFinal

/-! The two plane coordinates and the unit normal. -/
namespace Three.AxesPlane
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E}


structure UnitAxis (Q : Idx → E) (o : V E) : Prop where
  axis : o ⋆₃ o=1
  plane : Sphere.Flat o Q
  det : (Ruler.x Q ×₃ Ruler.y Q) ⋆₃ o≠0

lemma choose (p : Roots E) (b : Ruler.x Q ×₃ Ruler.y Q≠0) : ∃ o, UnitAxis Q o := by
  let n := Ruler.x Q ×₃ Ruler.y Q
  have t := Umbilic.pos b
  obtain ⟨l,e⟩ := p _ t
  have u : l≠0 := left_ne_zero_of_mul (e.trans_ne t.ne')
  refine ⟨l⁻¹ • n,?_,⟨?_,?_⟩,?_⟩
  · dsimp only [n]
    rw [mul_dot,dot_mul,←e]
    field_simp
  · exact (mul_dot _ _ _).trans (by rw [show n ⋆₃ Ruler.x Q=0 from cross_dot_l _ _,mul_zero])
  · exact (mul_dot _ _ _).trans (by rw [show n ⋆₃ Ruler.y Q=0 from cross_dot_r _ _,mul_zero])
  rw [dot_mul]
  exact mul_ne_zero (inv_ne_zero u) t.ne'

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma UnitAxis.live (p : UnitAxis Q o) : o≠0 := fun e => p.det (by rw [e,dot_zero])

lemma UnitAxis.stationary (p : UnitAxis Q o) (d : Delta g D) (q : Sphere.Flat o (D ∘ Q)) :
    D ∘ o=0 := by
  have a := congrArg D p.plane.1
  have b := congrArg D p.plane.2
  have c := congrArg D p.axis
  have y : o ⋆₃ (D ∘ Ruler.x Q)=0 := q.1
  have z : o ⋆₃ (D ∘ Ruler.y Q)=0 := q.2
  rw [dif_dot d.law,y,add_zero,d.law.zero,dot_comm] at a
  rw [dif_dot d.law,z,add_zero,d.law.zero,dot_comm] at b
  rw [dif_dot d.law,dot_comm (D ∘ o),d.law.one] at c
  apply perp_zero p.det a b
  apply mul_left_cancel₀ (show (2:E)≠0 by norm_num)
  linear_combination c

lemma UnitAxis.basic (p : UnitAxis Q o) (g : ℝ →+* E) : Basic g Q o := by
  intro D d v
  apply p.stationary d
  rw [v]
  exact ⟨dot_zero o,dot_zero o⟩

lemma UnitAxis.iff_flat (p : UnitAxis Q o) (d : Delta g D) :
    D ∘ o=0 ↔ Sphere.Flat o (D ∘ Q) := ⟨fun v => flat_change d v p.plane,p.stationary d⟩

end
end Three.AxesPlane
