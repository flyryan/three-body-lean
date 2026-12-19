import CollinearLower

/-! A sharp test for one free velocity on an always-collinear family. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}


theorem free_iff (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (f : Ruler.Fixed S) :
    (cartEquations S).height=(positionEquations S).height+5 ↔ ¬algebraicRates S := by
  constructor
  · intro k
    obtain ⟨i,z⟩ := (middle_case s p k).1
    exact fun e => z (e i)
  exact fun a => le_antisymm (rateLimit s p a) (lower s p f)

theorem dichotomy (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Ruler.Straight S) :
    (ℓ=0 ∧ (cartEquations S).height=(positionEquations S).height+5 ∧ oneFreeRate S) ∨
    ((cartEquations S).height=(positionEquations S).height+6 ∧ algebraicRates S ∧ finiteRates S) := by
  by_cases n : algebraicRates S
  · exact Or.inr ⟨(rates_iff p).mpr n,n,rates_finite s p n⟩
  obtain rfl := Ruler.straight_zero s p u a n
  have f := a.fixed s (first_order (fun _ i => (s i).1) u)
  have k := (free_iff s p f).mpr n
  exact Or.inl ⟨rfl,k,middle_case s p k⟩

end
end Three.Collinear
