import RigiditySpread

/-! A common force deformation cannot have three distinct fractional length rates. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b c d p q t s x y z k l u v w r f g : E} {D : E → E}


theorem Rate.triple (i : Rate D a b p q x y f) (j : Rate D a b p q t s g)
    (k : Rate D a b p q u v w) (l : Law D) :
    (x=t ∧ x=u) ∨ f=g ∨ f=w ∨ g=w := by
  by_cases n : p=0
  · exact Or.inl ⟨i.collapse j n,i.collapse k n⟩
  have r : D p=D p/p*p := (div_mul_cancel₀ _ n).symm
  rcases (i.reduce l r).collision (j.reduce l r) (k.reduce l r) l with h|h|h
  · exact Or.inr (.inl (i.equal j n h))
  · exact Or.inr (.inr (.inl (i.equal k n h)))
  · exact Or.inr (.inr (.inr (j.equal k n h)))

end
end Three.Rigidity
