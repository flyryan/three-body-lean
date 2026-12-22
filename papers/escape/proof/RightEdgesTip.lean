import RightMapFinal

/-! Swap the tips, including the two velocities. -/
namespace Three.RightEdges
noncomputable section
open Polynomial Three RatioLocal RatioNewton RightMass
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r l α β γ p q h t : E}
  {X Y V₁ V₂ : V E}


omit [CharZero E] in
lemma swap (m : Edges D k u v r l w X Y V₁ V₂) (l₀ : l≠0) :
    Edges D k v u l r w Y X V₂ V₁ := by
  refine ⟨m.law,⟨m.constant.1,m.constant.2.2,m.constant.2.1⟩,l₀,m.wz,m.yy,m.xx,?_,
    m.dy,m.dx,m.dp,m.du⟩
  rw [show X-Y= -(Y-X) by abel,show (-(Y-X)) ⋆₃ (-(Y-X))=(Y-X) ⋆₃ (Y-X) by simp [dot3]; ring]
  exact m.zz

variable [LinearOrder E] [IsStrictOrderedRing E]

theorem ordered (m : Edges D k u v r l w X Y V₁ V₂) (k₀ : 0<k) (u₀ : 0<u)
    (v₀ : 0<v) (l₀ : l≠0) (o : RightMass.order u v) (q : w^2=r^2+l^2) :
    D (l/r)=0 := by
  by_contra c
  have f:=add_pos k₀ v₀
  obtain ⟨a,p⟩:=RightMass.mass k₀ u₀ v₀ o
  obtain ⟨_,_,_,_,_,_,_,i⟩:=RightPhysical.physical m q f.ne' l₀ c
  exact RightMap.impossible (div_pos v₀ f).ne' (div_pos u₀ f).ne' p a i

end
end Three.RightEdges
