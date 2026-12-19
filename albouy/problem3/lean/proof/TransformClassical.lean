import NewtonRates

namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable (m : Data)
lemma scalar_mem (r) : sc r∈m.relation.range := ⟨C r,m.rel_C r⟩
lemma energy_mem : m.H∈m.relation.range := ⟨X none,m.rel_H⟩
lemma angular_mem : Inside m.relation.range m.L := fun i => ⟨X (some i),m.rel_L i⟩
lemma S_mem : m.S∈m.relation.range := Inside.dot m.angular_mem m.angular_mem
lemma classical_determined {D : Phase → Phase} (d : Law D)
    (c : ∀ r, D (sc r)∈m.relation.range) (h : D m.H∈m.relation.range)
    (l : Inside m.relation.range (D ∘ m.L)) :
    ∀ f∈m.relation.range, D f∈m.relation.range := by
  let R := m.relation.range
  have x (i) : D (m.relation (X i))∈R := by
    cases i with
    | none => rw [m.rel_H];exact h
    | some i => rw [m.rel_L];exact l i
  rintro _ ⟨F,rfl⟩
  induction F using MvPolynomial.induction_on with
  | C r => rw [m.rel_C];exact c r
  | add f g hf hg => rw [map_add,d.add];exact R.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul,prodD d]
    exact R.add_mem (R.mul_mem hf ⟨_,rfl⟩) (R.mul_mem ⟨_,rfl⟩ (x i))

namespace Transformation
variable {m : Data} {δ : ℝ → ℝ} {α s t : ℝ} {a : V ℝ} {D : Phase → Phase}
    (k : m.Transformation δ α s t a D)
include k

theorem change : m.Change D where
  law := k.law
  bracket := ⟨_,k.commutes⟩
  classical := by
    apply m.classical_determined k.law
    · intro r;rw [k.action.real];exact m.scalar_mem _
    · rw [k.H];exact m.relation.range.mul_mem (m.scalar_mem _) m.energy_mem
    · rw [k.L,turn]
      exact (m.angular_mem.scale (m.scalar_mem _)).plus
        (Inside.wedge (fun i => m.scalar_mem (a i)) m.angular_mem)

#print axioms change
end Transformation
end
end Three.RealPhase.Data
