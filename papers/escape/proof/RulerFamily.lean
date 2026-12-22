import RulerRotation

/-! Classification with algebraic velocity freedom, including all lineups. No condition on the sign of the energy or orientation of the line. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


theorem line_classification (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : Ruler.Straight S) (n : ¬algebraicRates S) :
    m.Persists S ↔ ℓ=0 ∧ Axial.tangent S := by
  refine ⟨fun u => ⟨Ruler.straight_zero s p u a n,
    Axial.first_order (fun _ i => (s i).1) u⟩,?_⟩
  rintro ⟨rfl,y⟩
  exact (a.classify s p c n).mpr y

theorem rotating_finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (l : ℓ≠0) (a : Ruler.Straight S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
    algebraicRates S ∧ finiteRates S := by
  have v : algebraicRates S :=
    Classical.byContradiction (fun n => l (Ruler.straight_zero s p u a n))
  exact ⟨(rates_iff p).mpr v,v,rates_finite s p v⟩

theorem middle_complete (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    m.Persists S ↔ (Ruler.Straight S ∨ m.isosceles S) ∧ Axial.tangent S := by
  by_cases a : Ruler.Straight S
  · obtain ⟨i,g⟩ := (middle_case s p k).1
    rw [a.classify s p c (fun z => g (z i)),and_iff_right (show Ruler.Straight S ∨ m.isosceles S from Or.inl a)]
  have b : ∃ r∈S, area r≠0 := by by_contra! n;exact a n
  rw [middle_classification s p c b k,or_iff_right a]

theorem free_complete (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (n : ¬algebraicRates S) :
    m.Persists S ↔ S=m.shell h 0 ∨
      (cartEquations S).height=5 ∧ (∃ r∈S, area r≠0) ∧ planeRelation S ∨
      (cartEquations S).height=6 ∧ onePlane S ∨
      (Ruler.Straight S ∨ m.isosceles S) ∧ Axial.tangent S := by
  constructor
  · intro u
    by_cases a : Ruler.Straight S
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl a,(a.classify s p c n).mp u⟩))
    have b : ∃ r∈S, area r≠0 := by by_contra! g;exact a g
    rcases (free_classification s p c b n).mp u with l|⟨k,e⟩|f|⟨g,r⟩
    · exact Or.inl l
    · exact Or.inr (Or.inl ⟨k,b,e⟩)
    · exact Or.inr (Or.inr (Or.inl f))
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr g,r⟩))
  rintro (e|⟨k,b,f⟩|⟨k,g⟩|⟨a|g,y⟩)
  · rw [e]
    exact (m.shell_real h 0).2.1
  · exact (fifth_complete s p k c).mpr ⟨rfl,b,f⟩
  · exact ((six_orientation s p k c).mpr g).1
  · exact (a.classify s p c n).mpr y
  by_cases a : Ruler.Straight S
  · exact (a.classify s p c n).mpr y
  have b : ∃ r∈S, area r≠0 := by by_contra! q;exact a q
  exact Axial.converse s p c b n g y

end
end Three.RealPhase.Data
