import SpanSpaceTransport

/-! Saturation forces preservation and the full two-dimensional generic choice of velocity. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


theorem zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (a : saturated m h 0 S) :
    (cartEquations S).height=(positionEquations S).height+4 := by
  have t := SpanSpace.triangle s p a
  have u := persists s a
  have no : ¬Shape.extra m h 0 S := by
    rintro ⟨f,d,r,v,n⟩
    obtain ⟨w,i,j⟩ := complete_gram t a r v
    exact n (j ▸ d w i)
  rcases rate_trichotomy s p u t with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩
  · exact k
  · exact False.elim (no (middle_extra s p u k).1)
  refine False.elim (no ((Shape.prime s p u).mpr ⟨?_,?_⟩))
  · rw [k]
    exact le_add_self
  intro _ j i
  have e := add_le_add_left (Tilt.rank s p i) 6
  rw [←k,j] at e
  norm_num at e

theorem sufficient (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : saturated m h ℓ S) :
    m.Persists S ∧ (cartEquations S).height=(positionEquations S).height+4 := by
  refine ⟨persists s a,?_⟩
  by_cases g : ℓ=0
  · subst ℓ
    exact SpanSpace.zero s p a
  exact nonzero s p a g

end
end Three.SpanSpace
