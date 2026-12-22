import IncidenceConverse

/-! A single prime homogeneous equation tests every height-five family on a fixed joint level, at triangles and at lineups. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime) :
    (m.algebraicOnEnergy h S ∧ m.Persists S ∧ (cartEquations S).height=5) ↔
    (ℓ=0 ∧ ∃ F : Normals, Prime F ∧ F.IsHomogeneous F.totalDegree ∧ S=locus m h F) := by
  constructor
  · rintro ⟨c,u,k⟩
    obtain ⟨g,w⟩ := fifth s p c u k
    obtain ⟨F,f⟩ := w.generator
    exact ⟨g,F,f.1,f.2.1,w.locus f⟩
  rintro ⟨rfl,F,a,b,rfl⟩
  have w := converse b a.ne_zero p
  exact ⟨w.closed,w.flow,by rw [w.k,w.d];norm_num⟩

theorem canonical (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (k : (cartEquations S).height=5) :
    ℓ=0 ∧ ∃ F : Normals, Generator S F ∧ S=locus m h F ∧
      (∀ n, eval n F=0 ↔ ∃ r∈S, area r≠0 ∧ ∃ t : ℝ, n=t • area r) ∧
      (∀ P : Normals, Prime P → (∀ r∈S, eval (area r) P=0) → Associated F P) ∧
      (∀ r∈m.shell h 0, axial r → r∈S) ∧
      (∀ r∈m.shell h 0, ∀ i, probe r i≠0 → (r∈S ↔ eval (probe r i) F=0)) := by
  obtain ⟨g,w⟩ := fifth s p c u k
  obtain ⟨F,f⟩ := w.generator
  exact ⟨g,F,f,w.locus f,w.equation f,fun _ => w.unique f,fun _ => w.longitudinal,
    fun _ v _ j => (w.decision v j).trans (f.zero _)⟩

end
end Three.Incidence
