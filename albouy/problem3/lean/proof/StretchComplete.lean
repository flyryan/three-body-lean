import StretchAlternatives

/-! A classification in terms of actual side and direction data. No differential test or a priori symmetry condition occurs as a hypothesis. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} 


theorem middle_geometry (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    m.Persists S ↔ Stretch.Linear S ∨ Stretch.Mirror m S := by
  obtain ⟨i,a⟩ := (middle_case s p k).1
  have n : ¬algebraicRates S := fun z => a (z i)
  exact ⟨fun u => Stretch.geometric s p u n ((middle_complete s p c k).mp u).1,
    Stretch.sufficient s p c n⟩

theorem free_geometry (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (n : ¬algebraicRates S) :
    m.Persists S ↔ S=m.shell h 0 ∨
      (cartEquations S).height=5 ∧ (∃ r∈S, area r≠0) ∧ planeRelation S ∨
      (cartEquations S).height=6 ∧ onePlane S ∨
      Stretch.Linear S ∨ Stretch.Mirror m S := by
  constructor
  · intro u
    rcases (free_complete s p c n).mp u with a|a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    exact Or.inr (Or.inr (Or.inr (Stretch.geometric s p u n a.1)))
  intro g
  rcases g with a|a|a|a
  · exact (free_complete s p c n).mpr (Or.inl a)
  · exact (free_complete s p c n).mpr (Or.inr (Or.inl a))
  · exact (free_complete s p c n).mpr (Or.inr (Or.inr (Or.inl a)))
  exact Stretch.sufficient s p c n a

theorem intrinsic_geometry (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (g : Shape.extra m h 0 S) :
    Stretch.Linear S ∨ Stretch.Mirror m S ∨
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  by_cases a : algebraicRates S
  · exact Or.inr (Or.inr ⟨(rates_iff p).mpr a,a,rates_finite s p a⟩)
  by_cases b : Ruler.Straight S
  · exact Or.inl (Stretch.linear s p u b a)
  have t : ∃ r∈S, area r≠0 := by by_contra! l;exact b l
  have e := isosceles_of_extra s p u t g a
  exact (Stretch.geometric s p u a (Or.inr e)).imp_right Or.inl

end
end Three.RealPhase.Data
