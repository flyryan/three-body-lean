import VelocityGapFinal

/-! Two orthogonal radius vectors under distinct central accelerations. -/
namespace Three.SpinAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


structure Orth (x u y v : V E) : Prop where
  xy : x ⋆₃ y=0
  uy : u ⋆₃ y=0
  xv : x ⋆₃ v=0
  uv : u ⋆₃ v=0

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Orth.swap (w : Orth x u y v) : Orth y v x u :=
  ⟨by rw [dot_comm,w.xy],by rw [dot_comm,w.xv],
    by rw [dot_comm,w.uy],by rw [dot_comm,w.uv]⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Orth.parallel (w : Orth x u y v) :
    x ×₃ (y ×₃ v)=0 ∧ u ×₃ (y ×₃ v)=0 := by
  rw [double_cross,double_cross,w.xy,w.uy,w.xv,w.uv,zero_smul,zero_smul,sub_self]
  exact ⟨rfl,rfl⟩

lemma Orth.one_line (w : Orth x u y v) : x ×₃ u=0 ∨ y ×₃ v=0 := by
  by_cases h : y ×₃ v=0
  · exact .inr h
  have p := (Umbilic.pos h).ne'
  have j (a b : V E) (z : a ×₃ b=0) : b ×₃ a=0 := by rw [cross_flip,z,neg_zero]
  obtain ⟨c,j₁⟩ := Symmetry.Gram.Coordinates.proportional (j _ _ w.parallel.1) p
  obtain ⟨d,j₂⟩ := Symmetry.Gram.Coordinates.proportional (j _ _ w.parallel.2) p
  left
  rw [j₁,j₂,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma orthogonal [CharZero E] (l : Law F) (a : F ∘ x=u) (b : F ∘ y=v)
    (p : F ∘ u=c • x) (q : F ∘ v=d • y) (w : c≠d) (k : x ⋆₃ y=0) :
    Orth x u y v := by
  have i := congrArg F k
  rw [dif_dot l,a,b,l.zero] at i
  have j := congrArg F i
  rw [l.add,dif_dot l,dif_dot l,p,q,a,b,mul_dot,dot_mul,k,l.zero] at j
  have r : u ⋆₃ v=0 := by
    apply mul_left_cancel₀ (two_ne_zero (α:=E))
    linear_combination j
  have z := congrArg F r
  rw [dif_dot l,p,q,mul_dot,dot_mul,l.zero] at z
  have e : x ⋆₃ v=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr w)
    linear_combination z-d*i
  exact ⟨k,by rwa [e,add_zero] at i,e,r⟩

end
end Three.SpinAxis
