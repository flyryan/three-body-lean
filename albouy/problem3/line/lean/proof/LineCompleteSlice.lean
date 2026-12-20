import LineCompleteModel

/-! Polynomial closedness on each separate energy is enough to force saturation by one orbit. -/
namespace Three.LineComplete
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineLaunch LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


open MvPolynomial

def sliced (m : Data) (S : Set Snapshot) :=
  ∀ h, m.algebraicOnEnergy h {r | r∈S ∧ m.energy r.1 r.2=h}

def polynomial (m : Data) (S : Set Snapshot) :=
  ∃ (n : ℕ) (f : Fin n → CartesianRing),
    ∀ r, m.Valid r → (r∈S ↔ ∀ i, eval (cartVars r) (f i)=0)

theorem polynomial.sliced (z : polynomial m S) : sliced m S := by
  obtain ⟨n,f,w⟩ := z
  intro h
  refine ⟨n,f,fun r a => ?_⟩
  rw [Set.mem_ofPred_eq,w r a,and_comm]

theorem one_level (z : m.algebraicOnEnergy h S) : sliced m S := by
  obtain ⟨n,f,w⟩ := z
  intro h'
  by_cases k : h'=h
  · subst h'
    refine ⟨n,f,fun r a => ?_⟩
    rw [Set.mem_ofPred_eq,w r a,and_iff_left_of_imp And.left]
  refine ⟨1,fun _ => 1,fun r a => ?_⟩
  rw [Set.mem_ofPred_eq,w r a]
  constructor
  · rintro ⟨⟨d,_⟩,e⟩
    exact (k (e.symm.trans d)).elim
  rintro ⟨_,z⟩
  exact (one_ne_zero ((map_one _).symm.trans (z 0))).elim

theorem saturates (z : sliced m S) (a : m.CartesianMotion I p v) (i : s∈I)
    (j : arc I p v ⊆ S) : hull m (p s,v s) ⊆ S := by
  obtain ⟨n,f,k⟩ := z (m.energy (p s) (v s))
  have l := at_level a i
  have e : ∀ u, f u∈cartEquations (arc I p v) := by
    intro u
    exact cart_iff.mpr fun b t =>
      ((k b (valid a b t)).mp ⟨j t,(l t).2.1⟩).2 u
  rw [(same_equations a i).1] at e
  intro b t
  have y := level (l (holds i)) t
  exact ((k b t.1).mpr ⟨y.2.1,fun u => cart_iff.mp (e u) _ t⟩).1

end
end Three.LineComplete
