import FreeDirectionsList

/-! Every set in the list is a genuine invariant exception on the physical level. -/
namespace Three.FreeDirections
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction _root_.Three.SixField
variable {m : Data} {h : ℝ} {P J Q : Ideal Phase} {T S : Set Snapshot} {r : Snapshot} {n : ℕ}


theorem properties (a : S ∈ catalogue m h) :
    Free m h S ∧ S ⊂ m.shell h 0 ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
      6 ≤ (cartEquations S).height := by
  obtain ⟨P,⟨_,T,f,k⟩,rfl⟩ := a
  have s : Thin.family m P ⊆ m.shell h 0 :=
    fun _ j => (Frame.level_zero j.1).mp (k.onLevel.trans j.2)
  have g : 6 ≤ (cartEquations (Thin.family m P)).height := by
    rw [cartesian_count (S:=Thin.family m P) (m:=m) (fun _ j => j.1)]
    exact k.size.trans (Ideal.height_mono (Thin.below m P))
  refine ⟨larger f (inside f k) s,⟨s,?_⟩,?_,(same_locus s).mpr
    (Frame.exact_vanish (Thin.locus m P)),g⟩
  · intro v
    rw [Set.Subset.antisymm s v,(m.shell_real h 0).2.2.2.2] at g
    norm_num at g
  rw [m.correspondence (S:=Thin.family m P) (fun _ t => t.1),←Thin.locus]
  exact propagation k.invariant

lemma witness (j : P ∈ list m h) :
    ∃ b : Phase, b ∈ P ∧ b ∉ equationsOf (m.shell h 0) := by
  obtain ⟨_,T,_,k⟩ := j
  by_contra! a
  have u : P ≤ equationsOf (m.shell h 0) := fun _ b => a _ b
  have y := k.size.trans (Ideal.height_mono u)
  rw [←cartesian_count (m:=m) (S:=m.shell h 0) (fun _ t => t.1),
      (m.shell_real h 0).2.2.2.2] at y
  norm_num at y

end
end Three.FreeDirections
