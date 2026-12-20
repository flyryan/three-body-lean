import RigidityApply

/-! Only equilateral configurations and isosceles configurations with equal partners survive. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere
variable {i k : Edge}


def symmetry (m : Data) (r : Edge → E) :=
  ∃ i j, i≠j ∧ Jacobi.opposite m i=Jacobi.opposite m j ∧ r i=r j

namespace Newton
variable (w : Newton m g Q r f)
include w

lemma same_iff {i j : Edge} : f i=f j ↔ r i=r j := by
  refine ⟨w.same,fun z => ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 (w.positive i).ne')
  rw [w.inverse,z,w.inverse]

lemma either {i j k : Edge} (d : Law D) (p : D ∘ Q=pull m g f Q)
    (x : i≠j) (y : i≠k) (z : j≠k) (e : f i=f j) :
    (f i=f k ∧ f i=f j) ∨ symmetry m r := by
  by_cases u : f i=f k
  · exact Or.inl ⟨u,e⟩
  exact Or.inr ⟨i,j,x,w.identify d p x y z e u,w.same e⟩

lemma alternative (d : Delta g D) (p : D ∘ Q=pull m g f Q)
    (l : D ∘ pull m g f Q=a • Q+b • pull m g f Q) :
    (∀ i j, f i=f j) ∨ symmetry m r := by
  have t : (f .x=f .y ∧ f .x=f .z) ∨ symmetry m r := by
    rcases w.coincidence d p l with h|h|h
    · exact (w.either (k:=.z) d.law p (by decide) (by decide) (by decide) h).imp And.symm id
    · exact w.either (k:=.y) d.law p (by decide) (by decide) (by decide) h
    refine (w.either (k:=.x) d.law p (by decide) (by decide) (by decide) h).imp ?_ id
    exact fun j => ⟨j.1.symm,j.1.symm.trans j.2⟩
  refine t.imp (fun h i j => ?_) id
  cases i <;> cases j <;> simp only [←h.1,←h.2]

theorem deform {K : E → E} (d : Delta g D) (p : D ∘ Q=pull m g f Q)
    (l : D ∘ pull m g f Q=a • Q+b • pull m g f Q)
    (k : Law K) (o : Sphere.spin m g Q (K ∘ Q)=0)
    (v : ∀ u : E, K ∘ Q≠u • Q) : symmetry m r :=
  (w.alternative d p l).resolve_left fun i =>
    (w.common_length i k rfl o).elim fun u z => v u z

end Newton

end
end Three.Rigidity
