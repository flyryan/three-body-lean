import SpanSpaceDense

/-! All states on the same level whose vectors lie in a member's span also belong. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


lemma obey (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (z : ∃ r∈S, area r≠0) (u : Restriction.All (positionEquations S))
    (l : ∀ r∈S, supported r) (j : r∈S) (w : below r r₀)
    (f : R) (e : f∈positionEquations S) :
    MvPolynomial.eval r₀.1.pair f=0 := by
  obtain ⟨i,b⟩ := basis (s j).1 (l r j)
  obtain ⟨a₁,a₂,g⟩ := b (r₀.1.b-r₀.1.a) (fun n k => (w n k).1)
  obtain ⟨b₁,b₂,t⟩ := b (r₀.1.c-r₀.1.b) (fun n k => (w n k).2.1)
  rw [Triple.pair,g,t]
  exact over_all s p z u l j i a₁ a₂ b₁ b₂ f e

theorem inside (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (a : ∃ r∈S, area r≠0) (l : ∀ r∈S, supported r) : saturated m h ℓ S := by
  intro r j t b w
  apply (Shear.compare s p c u k (Trace.level b) (Trace.persistent m t)).mpr _ (Trace.seed b.1)
  intro f e y d
  exact obey s p a (Shear.all s p u a k) l j (fun n i => Trace.keep_plane b.1 (w n i) y d) f e

theorem necessary (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4) :
    (∃ r∈S, area r≠0) ∧ saturated m h ℓ S := by
  have a := Sphere.triangle_required s p u k
  refine ⟨a,?_⟩
  by_cases b : ℓ=0
  · subst ℓ
    exact inside s p c u k a (fun _ i => Trace.state_plane (s i))
  rcases (least_above_positions s p u a k.le).2 with ⟨_,f⟩|⟨_,z,_⟩|⟨_,_,f⟩
  · rw [Sphere.entire s c f]
    exact fun _ _ _ i _ => i
  · exact False.elim (b z)
  exact inside s p c u k a (fun r i => ⟨_,b,f b r i⟩)

end
end Three.SpanSpace
