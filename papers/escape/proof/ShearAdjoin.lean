import ShearCoordinates

/-! Specializations survive adjoining each independent square root, with either target sign. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {L : Type} [Field L] {G H : Subring (E × L)} {r s t : E × L}
  {φ : domain →+* E} {ψ : domain →+* L}


def sound (G : Subring (E × L)) := ∀ a∈G, a.1=0 → a.2=0

structure Graph (B : Subring E) (G : Subring (E × L)) : Prop where
  zero : sound G
  into : ∀ a∈G, a.1∈B

lemma Graph.adjoin (x : Graph B G) (u : FieldInside B)
    (w : r*r∈G) (z : r.1*r.1∈B) (n : ¬Sq B (r.1*r.1)) :
    Graph (root B r.1 z) (root G r w) := by
  constructor
  · rintro _ ⟨a,h,b,i,rfl⟩ e
    change a.1+b.1*r.1=0 at e
    have y := independent u n (x.into a h) (x.into b i) e
    rw [y,zero_mul,add_zero] at e
    change a.2+b.2*r.2=0
    rw [x.zero a h e,x.zero b i y,zero_mul,add_zero]
  rintro _ ⟨a,h,b,i,rfl⟩
  exact ⟨a.1,x.into a h,b.1,x.into b i,rfl⟩

lemma added (w : r*r∈G) : r∈root G r w :=
  ⟨0,G.zero_mem,1,G.one_mem,by rw [one_mul,zero_add]⟩

lemma included (w : r*r∈G) : G≤root G r w := fun _ j => old_mem w j

end
end Three.Shear
