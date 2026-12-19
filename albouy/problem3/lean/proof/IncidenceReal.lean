import IncidenceGenerator

/-! Every real projective zero of the normal equation is realized by an actual triangle in the family. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma area_square (r : Snapshot) :
    area r ⋆₃ area r=Shape.gram r (0,0)*Shape.gram r (1,1)-Shape.gram r (0,1)^2 :=
  cross_sq (r.1.b-r.1.a) (r.1.c-r.1.b)

lemma remains (t : area r≠0) (u : Shape.gram r₀=Shape.gram r) : area r₀≠0 := by
  have h : area r₀ ⋆₃ area r₀=area r ⋆₃ area r := by
    rw [area_square,area_square,u]
  intro e
  rw [e,zero_dot] at h
  exact (norm_positive t).ne h

theorem Case.real (w : Case m h S) (n : V ℝ) :
    cone S n ↔ ∃ r∈S, area r≠0 ∧ ∃ t : ℝ, n=t • area r := by
  obtain ⟨r,k,v⟩ := w.tri
  constructor
  · intro b
    by_cases e : n=0
    · exact ⟨r,k,v,0,by rw [zero_smul,e]⟩
    obtain ⟨s,p,i,l⟩ := transport (w.shell k) e
    have a := remains v l
    refine ⟨s,w.contains e b p i,a,tilt_real a ?_⟩
    rw [cross_flip,SpanSpace.parallel i,neg_zero]
  rintro ⟨t,j,_,v,rfl⟩
  exact w.allowed j 1 v

theorem Case.equation (w : Case m h S) (g : Generator S F) :
    ∀ n : V ℝ, eval n F=0 ↔ ∃ r∈S, area r≠0 ∧ ∃ t : ℝ, n=t • area r :=
  fun n => (g.zero n).symm.trans (w.real n)

theorem Case.unique (w : Case m h S) (g : Generator S F) {P : Normals} (i : Prime P)
    (z : ∀ r∈S, eval (area r) P=0) : Associated F P := by
  have k : P∈ideal S := by
    change atArea P∈positionEquations S
    intro r j
    rw [Triple.pair,eval_area]
    exact z r j
  have v := w.primeNormals
  rw [g.2.2] at k
  exact g.1.irreducible.associated_of_dvd i.irreducible (Ideal.mem_span_singleton.mp k)

end
end Three.Incidence
