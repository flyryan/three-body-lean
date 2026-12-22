import SpinTurnSlope

/-! Specialize the slope to zero. The resulting direction is arbitrary. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}


theorem aim (d : Delta g F) (j : F ∘ o=0) (k : F ∘ e=0)
    (l : o≠0) (a : e≠0) (u : o ⋆₃ e=0) (v : o ⋆₃ x=0) (b : x ×₃ (F ∘ x)≠0) :
    ∃ (L : Link g g) (r : E), L.vec (r • x) e ∧ L.vec e e := by
  obtain ⟨p,q,h⟩ := in_plane l a u v
  have c : F ∘ (o ×₃ e)=0 := by rw [dif_cross d.law,j,k,zero_cross,cross_zero,add_zero]
  obtain ⟨r,t,n,m⟩ := slope d.law k c h b
  obtain ⟨L,f,s⟩ := freely d n 0
  have A : L.vec e e := fun i => f _ (congrFun k i)
  have B : L.vec (o ×₃ e) (o ×₃ e) := fun i => f _ (congrFun c i)
  have i := L.sum A (L.scale s B)
  rw [zero_smul,add_zero] at i
  exact ⟨L,r,m.symm ▸ i,A⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma unit_ne (e' : e ⋆₃ e=1) : e≠0 := by
  intro t
  rw [t,zero_dot] at e'
  exact zero_ne_one e'

lemma bisector (d : Law F) (k : F ∘ e=0) (p : e ⋆₃ e=1) (q : x ⋆₃ x=1)
    (b : x ×₃ (F ∘ x)≠0) : (x+e) ×₃ (F ∘ (x+e))≠0 := by
  have y : x+e≠0 := by
    intro a
    exact b (still d k (c:=-1) (by rw [neg_one_smul];exact eq_neg_of_add_eq_zero_left a))
  have n := (Umbilic.pos y).ne'
  intro i
  rw [dif_add d,k,add_zero] at i
  obtain ⟨c,h⟩ := Symmetry.Gram.Coordinates.proportional i n
  have j := congrArg F q
  rw [dif_sq d,h,dot_mul,d.one,dot_add] at j
  have w : c≠0 := fun v => b (by rw [h,v,zero_smul,cross_zero])
  apply n
  have f := (mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left two_ne_zero)).resolve_left w
  rw [add_dot,dot_add,dot_add,dot_comm e x,p,←q]
  rw [f,zero_add,add_comm,f]

end
end Three.SpinTurn
