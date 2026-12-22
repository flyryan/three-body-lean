import IncidenceEveryLine

/-! A nonzero homogeneous equation whose family is prime forces height five. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma detected (b : F≠0) : ∃ x y : V ℝ, eval (x ×₃ y) F≠0 := by
  by_contra! k
  apply b
  apply MvPolynomial.funext
  intro n
  obtain ⟨x,l,y⟩ := perpendicular n
  obtain ⟨z,e⟩ := recover l y
  rw [map_zero,←e]
  exact k _ _

lemma relation (m : Data) (h : ℝ) {d : ℕ} (a : F.IsHomogeneous d) (b : F≠0) :
    planeRelation (locus m h F) := by
  refine ⟨F,detected b,fun r i t => ?_⟩
  change eval (t • probe r 1) F=0
  rw [a.eval_smul,i.2 1,mul_zero]

theorem converse {d : ℕ} (a : F.IsHomogeneous d) (b : F≠0)
    (p : (cartEquations (locus m h F)).IsPrime) : Case m h (locus m h F) := by
  have s : locus m h F ⊆ m.shell h 0 := fun _ i => i.1
  have c := closed m h F
  have v := saturated m h a
  have t := SpanSpace.triangle s p v
  obtain ⟨u,k⟩ := SpanSpace.sufficient s p v
  have n : locus m h F ≠ m.shell h 0 := fun e => (plane_proper s (relation m h a b)).2 e.ge
  have y := not_plane (has_snapshot ((same_prime s).mp p))
  refine ⟨s,p,c,u,?_,k⟩
  rcases (least_above_positions s p u t k.le).2 with ⟨_,f⟩|⟨g,_⟩|⟨_,l,_⟩
  · exact False.elim (n (Sphere.entire s c f))
  · exact g
  exact False.elim (y l)

end
end Three.Incidence
