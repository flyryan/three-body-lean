import UmbilicThird

/-! Classification in homogeneous shape coordinates. Limitation of
the shape differential and an active velocity variation force a
bisecting plane. The remaining collision direction is in that plane. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {m : Model E} {F Z : E → E}

def Model.Mirror (m : Model E) : Prop :=
  ∃ i j k : I, j≠i ∧ k≠i ∧ k≠j ∧
    m.p i ⋆₃ m.x=m.p j ⋆₃ m.x ∧ m.p i ⋆₃ m.p k=m.p j ⋆₃ m.p k

theorem classify (r : Roots E) (g : m.Geometry c) (p : m.Positive)
    (f : m.Motion c F) (z : m.Variation c Z) (l : Limited c m.x) :
    m.Mirror := by
  obtain ⟨n,a,b,t,u⟩ := g.normal p z r f l
  obtain ⟨D,v⟩ := slice g f t u (g.size_moves p f t)
  obtain ⟨hb,y,_⟩ := g.origin p f t u v
  subst b
  obtain ⟨A,B,s,h,e⟩ := g.balance p f t u v
  obtain ⟨i,j,k,w,b⟩ := v.reflection g p y s h e
  obtain ⟨q,j₁,j₂⟩ := third k
  have pos := b _ y
  have normal := g.normal_force p f t u y
  exact ⟨i,j,q,k,j₁,j₂,pos,b _ (g.remaining p v k j₁ j₂ w normal pos)⟩

#print axioms classify
end
end Three.Umbilic
