import RigidityInterpolation

/-! Rigidity of a Newtonian deformation with a two-dimensional invariant span. The derivation need not be physical time. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere
variable {i k : Edge}


def closed (Q A : Idx → E) (D : E → E) : Prop :=
  ∃ a b : E, D ∘ A=a • Q+b • A

def transverse (m : Data) (g : ℝ →+* E) (Q : Idx → E) : Prop :=
  ∃ K : E → E, Law K ∧ Sphere.spin m g Q (K ∘ Q)=0 ∧ ∀ u : E, K ∘ Q≠u • Q

namespace Newton
variable (w : Newton m g Q r f)
include w

theorem classify (d : Delta g D) (p : D ∘ Q=pull m g f Q) :
    closed Q (pull m g f Q) D ↔ (∀ i j, r i=r j) ∨ symmetry m r := by
  constructor
  · rintro ⟨a,b,l⟩
    exact (w.alternative d p l).imp (fun e i j => w.same (e i j)) id
  rintro (z | ⟨i,j,n,_,e⟩)
  · exact converse d p (i:=.x) (j:=.y) (by decide) (w.same_iff.mpr (z _ _))
  exact converse d p n (w.same_iff.mpr e)

theorem isosceles_iff (d : Delta g D) (p : D ∘ Q=pull m g f Q)
    (t : transverse m g Q) :
    closed Q (pull m g f Q) D ↔ symmetry m r := by
  obtain ⟨K,k,o,v⟩ := t
  exact ⟨fun ⟨_,_,l⟩ => w.deform d p l k o v, fun h => (w.classify d p).mpr (.inr h)⟩

end Newton

end
end Three.Rigidity
