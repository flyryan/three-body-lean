import TiltNormal
import TiltRank

/-! On every joint level of energy and angular momentum, a
height-six invariant prime has a polynomial restriction on plane
direction exactly when the positions have two independent equations.
Both cases reduce to one common plane. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
  (t : (cartEquations S).height=6)

include s p t
theorem six_fixed (u : m.Persists S) (b : planeRelation S) :
    onePlane S ∧ (ℓ≠0 → ∀ r∈S, Frame.inPlane ℓ r) := by
  by_cases l : ℓ=0
  · subst ℓ
    exact ⟨six_plane s p t u b,fun z => (z rfl).elim⟩
  have w := Tilt.normal s p t u l b
  exact ⟨⟨_,l,w⟩,fun _ => w⟩

theorem six_orientation (c : m.algebraicOnEnergy h S) :
    (m.Persists S ∧ planeRelation S) ↔ onePlane S := by
  refine ⟨fun z => (six_fixed s p t z.1 z.2).1,fun z => ⟨?_,one_relation z⟩⟩
  obtain ⟨n,v,w⟩ := z
  exact Flat.suffices_plane s p t.le c v w

theorem six_two (c : m.algebraicOnEnergy h S) :
    (m.Persists S ∧ 2≤(positionEquations S).height) ↔ onePlane S := by
  constructor
  · rintro ⟨u,k⟩
    exact (six_fixed s p t u (Tilt.two_plane s p t.le u k)).1
  exact fun b => ⟨((six_orientation s p t c).mpr b).1,Tilt.rank s p b⟩

theorem six_classification (u : m.Persists S) :
    (onePlane S ∧ (positionEquations S).height=2 ∧
      (ℓ≠0 → ∀ r∈S, Frame.inPlane ℓ r)) ∨
    (¬planeRelation S ∧ (positionEquations S).height≤1 ∧
      ∀ ω D, m.Spin ω D → ω ×₃ ℓ=0 → Maintains D (equationsOf S)) := by
  by_cases b : planeRelation S
  · obtain ⟨k,v⟩ := six_fixed s p t u b
    exact Or.inl ⟨k,le_antisymm (Tilt.at_most_two s p t.le u) (Tilt.rank s p k),v⟩
  have z : ¬2≤(positionEquations S).height := fun y => b (Tilt.two_plane s p t.le u y)
  have r : (positionEquations S).height≤1 :=
    (ENat.lt_add_one_iff (by simp)).mp (by rw [show (1:ℕ∞)+1=2 by norm_num];exact lt_of_not_ge z)
  exact Or.inr ⟨b,r,fun _ _ a e => a.rigid_plane s e u p t (Or.inr b)⟩

end
end Three.RealPhase.Data
