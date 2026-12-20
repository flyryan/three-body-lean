import SixFieldCount

/-! Transfer the coefficient restriction to all ordinary physical families of the stated height. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}


def candidate (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot) :=
  S ⊆ m.shell h ℓ ∧ m.Persists S ∧ (cartEquations S).IsPrime ∧
    (cartEquations S).height=6 ∧ (ℓ≠0 ∨ ¬positionRelation S)

def loci (m : Data) (h : ℝ) (ℓ : V ℝ) :=
  {S | candidate m h ℓ S ∧ m.algebraicOnEnergy h S}

def ideals (m : Data) (h : ℝ) (ℓ : V ℝ) :=
  {P | P.IsPrime ∧ P.height=6 ∧ m.joint h ℓ≤P ∧ m.Invariant P ∧ (ℓ≠0 ∨ Horizontal P)}

lemma identify (k : candidate m h ℓ S) : equationsOf S∈ideals m h ℓ := by
  obtain ⟨s,u,p,t,g⟩ := k
  have a : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have b := (same_prime s).mp p
  rw [cartesian_count a] at t
  refine ⟨b,t,level_below s,invariant_set a u,g.imp_right ?_⟩
  intro n
  exact Classical.byContradiction fun w => n ((horizontal_iff a b).mp w)

lemma equation_set (p : P∈ideals m h ℓ) : P=descended m h ℓ P := by
  obtain ⟨a,b,c,d,e⟩ := p
  exact descent a b c d e

lemma restore (k : S∈loci m h ℓ) :
    m.restore '' Zeros (equationsOf S)=S := by
  rw [physical_closed k.1.1 k.2,Set.image_image]
  ext r
  constructor
  · rintro ⟨t,z,rfl⟩
    change m.restore (relative t) ∈ S
    rwa [m.restore_rel (k.1.1 z).1]
  exact fun z => ⟨r,z,m.restore_rel (k.1.1 z).1⟩

end
end Three.SixField
