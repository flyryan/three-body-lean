import ThinCoefficients

/-! A countable list of proper invariant sets on the real physical level. -/
namespace Three.Thin
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}


def family (m : Data) (P : Ideal Phase) : Set Snapshot :=
  {x | m.Valid x ∧ P≤RingHom.ker (observe (relative x))}

def catalogue (m : Data) (h : ℝ) (ℓ : V ℝ) :=
  family m '' {P | exceptional m h ℓ P ∧ fixed m h ℓ P ∧ (family m P).Nonempty}

lemma countable (m : Data) (h : ℝ) (ℓ : V ℝ) : (catalogue m h ℓ).Countable :=
  by
    unfold catalogue
    apply Set.Countable.image
    apply (SixField.count m h ℓ).mono
    exact fun _ k => descent k.2.1

lemma locus (m : Data) (P : Ideal Phase) : Zeros P=relative '' family m P :=
  Frame.exact_locus (m:=m) (fun _ j => j.1) (fun _ k => ⟨fun t => ⟨k,t⟩,fun t => t.2⟩)

lemma below (m : Data) (P : Ideal Phase) : P ≤ equationsOf (family m P) := by
  rintro f z _ ⟨r,k,rfl⟩
  exact k.2 z

lemma high (k : exceptional m h ℓ P) : 6≤(cartEquations (family m P)).height := by
  rw [cartesian_count (S:=family m P) (m:=m) (fun _ j => j.1)]
  exact k.size.trans (Ideal.height_mono (below m P))

theorem properties (k : S∈catalogue m h ℓ) :
    S.Nonempty ∧ S ⊂ m.shell h ℓ ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
      6≤(cartEquations S).height := by
  obtain ⟨P,⟨y,_,e⟩,rfl⟩ := k
  have s : family m P ⊆ m.shell h ℓ :=
    fun _ j => (Frame.level_zero j.1).mp (y.onLevel.trans j.2)
  refine ⟨e,⟨s,?_⟩,?_,(same_locus s).mpr (Frame.exact_vanish (locus m P)),high y⟩
  · intro v
    have a := high y
    rw [Set.Subset.antisymm s v,(m.shell_real h ℓ).2.2.2.2] at a
    norm_num at a
  rw [m.correspondence (S:=family m P) (fun _ t => t.1),←locus]
  exact propagation y.invariant

end
end Three.Thin
