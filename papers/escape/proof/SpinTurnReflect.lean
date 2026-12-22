import SpinTurnProject

/-! Reflection of a unit target in the bisector line recovers a moving unit vector. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma reflection {r : E} (p : e ⋆₃ e=1) (q : x ⋆₃ x=1) (w : y=r • (x+e))
    (n : y ⋆₃ y≠0) : (2*(y ⋆₃ e)/(y ⋆₃ y)) • y-e=x := by
  have a : 2*(y ⋆₃ e)*r=y ⋆₃ y := by
    rw [w,mul_dot,mul_dot,dot_mul,add_dot,add_dot,dot_add,dot_add,dot_comm e x,q,p]
    ring
  have h : 2*(y ⋆₃ e)/(y ⋆₃ y)*r=1 := by rw [div_mul_eq_mul_div,a,div_self n]
  exact sub_eq_iff_eq_add.mpr (by
    conv_lhs => rhs;rw [w]
    rw [smul_smul,h,one_smul])

theorem turn (d : Delta g F) (j : F ∘ o=0) (k : F ∘ e=0)
    (l : o≠0) (p : e ⋆₃ e=1) (q : x ⋆₃ x=1) (u : o ⋆₃ e=0) (v : o ⋆₃ x=0)
    (b : x ×₃ (F ∘ x)≠0) : ∃ L : Link g g, L.vec x e := by
  obtain ⟨L,r,i,a⟩ := aim d j k l (unit_ne p) u (by rw [dot_add,v,u,add_zero])
    (bisector d.law k p q b)
  have n := p.trans_ne one_ne_zero
  have s := L.dot i i
  have h := L.difference (L.scale (L.div (L.times L.two (L.dot i a)) s n) i) a
  rw [reflection p q rfl (L.nz s n),p,mul_one,div_one,two_smul,add_sub_cancel_right] at h
  exact ⟨L,h⟩

end
end Three.SpinTurn
