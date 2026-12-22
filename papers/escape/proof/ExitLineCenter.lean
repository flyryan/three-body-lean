import ExitLineLength

/-! One pair must have a center different from the other two. -/
namespace Three.ExitLine
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve ExitPlane
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


lemma not_all (p : Scalene v) (m : Data) (d : δ≠0) (h : ℝ) :
    ¬∀ i,center v (offset m v δ) i = h := by
  intro H
  apply p.independent m d (2*h)
  intro i
  rw [ExitPlane.slope,←H i,center,mul_assoc,div_mul_cancel₀ _ (p.positive _).ne']

lemma separate (a : Edge→ℝ) (h : ∀ h,¬∀ i,a i=h) :
    ∃ i,∀ j,i≠j→a i≠a j := by
  by_cases xy : a .x=a .y
  · have xz : a .x≠a .z := by
      intro eq
      exact h (a .x) (fun i=>by cases i; rfl; exact xy.symm; exact eq.symm)
    refine ⟨.z,fun j n=>?_⟩
    cases j
    · exact xz.symm
    · rw [←xy]
      exact xz.symm
    exact (n rfl).elim
  by_cases xz : a .x=a .z
  · refine ⟨.y,fun j n=>?_⟩
    cases j
    · exact Ne.symm xy
    · exact (n rfl).elim
    rw [←xz]
    exact Ne.symm xy
  refine ⟨.x,fun j n=>?_⟩
  cases j
  · exact (n rfl).elim
  · exact xy
  exact xz

theorem distinct (p : Scalene v) (m : Data) (d : δ≠0) :
    ∃ i,∀ j,i≠j→center v (offset m v δ) i≠center v (offset m v δ) j :=
  separate _ (not_all p m d)

end
end Three.ExitLine
