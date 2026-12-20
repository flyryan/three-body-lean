import FamilyComponent

/-! An enlargement is an algebraic family on the same physical
level, with unrestricted normal directions and a prescribed drop
in height. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction

structure Preserved (m : Data) (h : ℝ) (S : Set Snapshot) : Prop where
  level : S ⊆ m.shell h 0
  prime : (cartEquations S).IsPrime
  triangle : ∃ r∈S, area r≠0
  motion : m.Persists S

structure Enlargement (m : Data) (h : ℝ) (S T : Set Snapshot) (e : ℕ∞) : Prop where
  contains : S ⊆ T
  family : Preserved m h T
  algebraic : m.algebraicOnEnergy h T
  free : ¬planeRelation T
  loss : (cartEquations S).height=(cartEquations T).height+e

def axial (m : Data) (T : Set Snapshot) (n : V ℝ) : Prop :=
  ∃ ω : V ℝ, ω≠0 ∧ ω ⋆₃ n=0 ∧ ∃ D, m.Spin ω D ∧ Maintains D (equationsOf T)

def rotations (m : Data) (T : Set Snapshot) : Prop :=
  ∀ ω D, m.Spin ω D → Maintains D (equationsOf T)

variable {m : Data} {S T : Set Snapshot} {h : ℝ} {ω : V ℝ} {D : Phase → Phase}

lemma Preserved.rotate (g : Preserved m h S) (a : m.Spin ω D)
    (w : ¬Maintains D (equationsOf S)) :
    ∃ T, S ⊆ T ∧ Preserved m h T ∧ m.algebraicOnEnergy h T ∧
      (cartEquations S).height=(cartEquations T).height+1 ∧
      equationsOf T=core a.change.law (equationsOf S) ∧ Maintains D (equationsOf T) := by
  obtain ⟨U,i,j,u,p,t,e,f⟩ := a.extend g.level (cross_zero _) g.motion g.prime w
  obtain ⟨r,k,v⟩ := g.triangle
  have b := i.trans (sub j)
  refine ⟨locus m U,b,⟨Family.level j,?_,⟨r,b k,v⟩,persists j u⟩,closed j,?_,?_,?_⟩
  · rwa [cart j]
  · rwa [cart j]
  · rwa [equations j]
  · rwa [equations j]

lemma contains_triangle (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (i : T ⊆ S) (k : ∃ r∈T, area r≠0) : Preserved m h S := by
  obtain ⟨r,j,v⟩ := k
  exact ⟨s,p,⟨r,i j,v⟩,u⟩

lemma low_rotation (g : Preserved m h T) (b : ¬planeRelation T)
    (t : (cartEquations T).height=6) : rotations m T :=
  fun _ _ a => a.rigid_plane g.level (cross_zero _) g.motion g.prime t (.inr b)

end
end Three.RealPhase.Data.Family
